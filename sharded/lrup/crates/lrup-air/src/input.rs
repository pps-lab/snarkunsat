use p3_air::{Air, BaseAir, WindowAccess};
use p3_field::Field;
use p3_lookup::{InteractionBuilder, LookupBus};
use p3_matrix::dense::RowMajorMatrix;

const COPY_BUS: LookupBus<'static> = LookupBus::new("copy");

mod cols {
    pub const ID: usize = 0;
    pub const POS: usize = 1;
    pub const LIT: usize = 2;
    pub const IS_LAST: usize = 3;

    pub const PREPROCESSED_WIDTH: usize = 4;

    pub const USE: usize = 0;

    pub const MAIN_WIDTH: usize = 1;
}

#[derive(Clone)]
pub struct InputAir {
    pub id_start: usize,
    pub clauses: Vec<Vec<i32>>,
}

impl InputAir {
    pub fn padded_height(&self) -> usize {
        let num_rows: usize = self.clauses.iter().map(|c| c.len()).sum();
        num_rows.next_power_of_two()
    }
}

impl<F: Field> BaseAir<F> for InputAir {
    fn width(&self) -> usize {
        cols::MAIN_WIDTH
    }

    fn preprocessed_width(&self) -> usize {
        cols::PREPROCESSED_WIDTH
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        let height = self.padded_height();
        let width = cols::PREPROCESSED_WIDTH;
        let mut v = Vec::with_capacity(height * width);
        for (i, clause) in self.clauses.iter().enumerate() {
            debug_assert!(!clause.is_empty());
            let id = self.id_start + i;
            let len = clause.len();
            for (j, &lit) in clause.iter().enumerate() {
                let lit_f = if lit > 0 {
                    F::from_u32(lit as u32)
                } else {
                    -F::from_u32((-lit) as u32)
                };
                v.push(F::from_usize(id));
                v.push(F::from_usize(j + 1));
                v.push(lit_f);
                v.push(F::from_bool(j + 1 == len));
            }
        }
        // Pad rows are (0, 0, 0, 0): position 0 is unreachable by any
        // consumer (consumer `pos` ramps from 1), so a pad row's `use` is
        // uncitable and needs no `is_real` gate.
        v.resize(height * width, F::ZERO);
        Some(RowMajorMatrix::new(v, width))
    }
}

impl<AB: InteractionBuilder<F: Field>> Air<AB> for InputAir {
    fn eval(&self, builder: &mut AB) {
        let preprocessed = builder.preprocessed().clone();
        let p_local = preprocessed.current_slice();
        let main = builder.main();
        let m_local = main.current_slice();

        let id = p_local[cols::ID];
        let pos = p_local[cols::POS];
        let lit = p_local[cols::LIT];
        let is_last = p_local[cols::IS_LAST];
        let use_val = m_local[cols::USE];

        // Note: `id_start` needs no constraint here. It is the first *derived*
        // id, the verifier computes it from the public clause list, and it
        // enters the transcript as a public value — so the prover never chooses
        // it. (In the committed-CNF variant of §2 the clause count stops being
        // public and an in-circuit binding does become necessary.)

        // (I1), (I2) are not used: no local constraints. `use` constancy
        // follows from COPY balance (every complete copy consumes each
        // position once), and pad rows sit at the unreachable position 0.

        // COPY bus: table entry (id, pos, lit, is_last) with multiplicity `use`
        COPY_BUS.table_entry(
            builder,
            [id.into(), pos.into(), lit.into(), is_last.into()],
            use_val.into(),
        );
    }
}
