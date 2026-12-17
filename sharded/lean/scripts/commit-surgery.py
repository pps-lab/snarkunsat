#!/usr/bin/env python3
"""Commitment-length malleability: append one extra digest to a commitment of a certificate.

    commit-surgery.py v3|v4 <in.cert> main|cp0 <out.cert> [shard]
    commit-surgery.py zk <in.cert> main|cp0|rnd|hidden-rnd|hidden-next|hidden-pre <out.cert> [shard]

A commitment is a bincode `Vec<Digest>`: a little-endian u64 length, then the digests.  The
honest prover always sends exactly one root (Merkle cap height 0).  This rewrites the
certificate so that the main commitment (`main`) or the first commit-phase commitment of FRI
(`cp0`) of one batch proof holds a second digest (a copy of its root): the length prefix
becomes 2 and the copy is inserted after the root.  Nothing else changes.

Layouts (`Verifier/Exec/Cert.lean`, `Verifier/V4/Exec/Cert.lean`):
* `v3`: `Certificate { batch_proof, id_end: u32 }`; a digest is 4 u64, an extension element 2;
* `v4` (spec v4.1): a digest is 6 u64, an extension element 3 (the cubic trinomial
  extension `x^3 - x - 1`); a certificate starting with `LRUPSHD1`
  is sharded (`u64` shard count, then per shard `batch_proof, id_end: u32`) and the batch of
  shard `shard` (default 0) is rewritten; any other is the monolithic `Certificate`;
* `zk`: a sharded ZK certificate (`LRUPZKS4`, `Verifier/V4/Exec/ZkCert.lean`): the magic,
  the embedded formula commitment (52 bytes: `u32` log height, 6 `u64`), the shard vector
  (per shard the batch proof alone: no `id_end`); each batch proof as `v4`, plus the hidden random-codeword openings after the instances, a
  salt vector in every batch opening and commit-phase step.  Targets `main`, `cp0` and `rnd`
  (the randomization commitment) get an extra digest as above; `hidden-rnd`, `hidden-next`
  and `hidden-pre` instead give one hidden opening vector one extra value (its length prefix
  + 1, a copy of its first value inserted after it): the vector of round 0 (random), matrix 0,
  point 0; of round 1 (main), matrix 0, point 1 (`ζ·g`, which is not the point the Merkle
  dimensions are read from); of round 3, matrix 0, point 0 (in shard 0 the hiding
  preprocessed round, T_input's skeleton).
"""
import struct
import sys

MAGIC = b'LRUPSHD1'


def batch_proof(b, p, dsz, esz):
    """Walk one `BatchProof` from offset `p`.  Returns its end and, for the main commitment
    and the first commit-phase commitment, `(length offset, end offset)`."""
    marks = {}

    def u64():
        nonlocal p
        v = struct.unpack_from('<Q', b, p)[0]
        p += 8
        return v

    def u8():
        nonlocal p
        v = b[p]
        p += 1
        return v

    def fixed(sz):
        nonlocal p
        n = u64()
        p += n * sz

    def skip(n):
        nonlocal p
        p += n

    def opt(f):
        t = u8()
        assert t in (0, 1), 'bad option tag'
        if t:
            f()

    def vec(f):
        for _ in range(u64()):
            f()

    def commit(name=None):
        start = p
        fixed(dsz)
        if name is not None:
            marks[name] = (start, p)

    efs = lambda: fixed(esz)

    def opened():
        efs(); opt(efs); opt(efs); opt(efs); vec(efs); opt(efs)

    def inst():
        opened(); efs(); efs()

    def batch_opening():
        vec(lambda: fixed(8)); fixed(dsz)

    def step():
        u8(); efs(); fixed(dsz)

    def query():
        vec(batch_opening); vec(step)

    def fri():
        n = u64()
        for k in range(n):
            commit('cp0' if k == 0 else None)
        fixed(8); vec(query); efs(); skip(8)

    commit('main'); opt(commit); commit(); opt(commit); vec(inst); fri()
    vec(lambda: opt(lambda: skip(esz))); fixed(8)
    return p, marks


def zk_batch_proof(b, p):
    """Walk one ZK `BatchProof` from offset `p` (digest 48, extension element 24 bytes)."""
    marks = {}
    dsz, esz = 48, 24

    def u64():
        nonlocal p
        v = struct.unpack_from('<Q', b, p)[0]
        p += 8
        return v

    def u8():
        nonlocal p
        v = b[p]
        p += 1
        return v

    def fixed(sz):
        nonlocal p
        n = u64()
        p += n * sz

    def opt(f):
        t = u8()
        assert t in (0, 1), 'bad option tag'
        if t:
            f()

    def vec(f):
        for _ in range(u64()):
            f()

    def commit(name=None):
        start = p
        fixed(dsz)
        if name is not None:
            marks[name] = (start, p)

    efs = lambda: fixed(esz)

    def opened():
        efs(); opt(efs); opt(efs); opt(efs); vec(efs); opt(efs)

    def inst():
        opened(); efs(); efs()

    def hidden():
        for r in range(u64()):
            for m in range(u64()):
                for q in range(u64()):
                    start = p
                    efs()
                    if (r, m, q) == (0, 0, 0):
                        marks['hidden-rnd'] = (start, p)
                    if (r, m, q) == (1, 0, 1):
                        marks['hidden-next'] = (start, p)
                    if (r, m, q) == (3, 0, 0):
                        marks['hidden-pre'] = (start, p)

    def batch_opening():
        vec(lambda: fixed(8)); vec(lambda: fixed(8)); fixed(dsz)

    def step():
        u8(); efs(); vec(lambda: fixed(8)); fixed(dsz)

    def query():
        vec(batch_opening); vec(step)

    def fri():
        n = u64()
        for k in range(n):
            commit('cp0' if k == 0 else None)
        fixed(8); vec(query); efs(); p_skip(8)

    def p_skip(n):
        nonlocal p
        p += n

    commit('main'); opt(commit); commit(); opt(lambda: commit('rnd')); vec(inst); hidden(); fri()
    vec(lambda: opt(lambda: p_skip(esz))); fixed(8)
    return p, marks


# The magic and the embedded formula commitment (`u32` log height, 6 `u64` root words).
ZK_HEADER = 8 + 4 + 48


def zk_main(src, target, dst, shard):
    b = open(src, 'rb').read()
    assert b[:8] == b'LRUPZKS4', 'not a sharded ZK certificate (LRUPZKS4)'
    p = ZK_HEADER
    n = struct.unpack_from('<Q', b, p)[0]
    p += 8
    batches = []
    for _ in range(n):
        end, marks = zk_batch_proof(b, p)
        batches.append(marks)
        p = end  # LRUPZKS4: a shard is its batch proof alone (no id_end)
    assert p == len(b), (p, len(b))
    marks = batches[shard]
    if target not in marks:
        sys.exit(f'no {target} in shard {shard}')
    lenpos, endpos = marks[target]
    n = struct.unpack_from('<Q', b, lenpos)[0]
    if target.startswith('hidden'):
        assert n >= 1, 'empty hidden vector'
        first = b[lenpos + 8:lenpos + 8 + 24]
        out = b[:lenpos] + struct.pack('<Q', n + 1) + b[lenpos + 8:lenpos + 8 + 24] + first + \
            b[lenpos + 8 + 24:]
    else:
        assert n == 1, f'{target} commitment holds {n} digests, expected 1'
        root = b[lenpos + 8:lenpos + 8 + 48]
        out = b[:lenpos] + struct.pack('<Q', n + 1) + b[lenpos + 8:endpos] + root + b[endpos:]
    open(dst, 'wb').write(out)


def main():
    ver, src, target, dst = sys.argv[1:5]
    if ver == 'zk':
        zk_main(src, target, dst, int(sys.argv[5]) if len(sys.argv) > 5 else 0)
        return
    shard = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    dsz, esz = {'v3': (32, 16), 'v4': (48, 24)}[ver]
    b = open(src, 'rb').read()
    if ver == 'v4' and b[:8] == MAGIC:
        p = 8
        n = struct.unpack_from('<Q', b, p)[0]
        p += 8
        batches = []
        for _ in range(n):
            end, marks = batch_proof(b, p, dsz, esz)
            batches.append(marks)
            p = end + 4
        marks = batches[shard]
    else:
        end, marks = batch_proof(b, 0, dsz, esz)
        p = end + 4
    assert p == len(b), (p, len(b))
    if target not in marks:
        sys.exit(f'no {target} commitment')
    lenpos, endpos = marks[target]
    n = struct.unpack_from('<Q', b, lenpos)[0]
    assert n == 1, f'{target} commitment holds {n} digests, expected 1'
    root = b[lenpos + 8:lenpos + 8 + dsz]
    out = b[:lenpos] + struct.pack('<Q', n + 1) + b[lenpos + 8:endpos] + root + b[endpos:]
    open(dst, 'wb').write(out)


if __name__ == '__main__':
    main()
