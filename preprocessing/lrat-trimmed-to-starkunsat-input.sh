#!/bin/bash

# Limit memory to 16GB (16 * 1024 * 1024 KB = 16777216 KB)
ulimit -v 16777216

# Get the MPI rank to determine which group to process
RANK=${OMPI_COMM_WORLD_RANK}

CNF_DIR="$1"
TRIMMED_DIR="$2"
RESULT_DIR="$3"
SCRIPT_DIR="${SLURM_SUBMIT_DIR}"

mkdir -p "tmp/rank_${RANK}"
mkdir -p "$RESULT_DIR/group_${RANK}"

# Log file for this MPI rank
LOG_FILE="trimmed_to_input_rank_${RANK}.log"

echo "Starting trimmed-to-input for rank ${RANK} at $(date)" | tee -a "$LOG_FILE"
echo "Memory limit: $(ulimit -v) KB" | tee -a "$LOG_FILE"

for trimmed in "$TRIMMED_DIR/group_${RANK}"/*.trimmed; do
    rm -f core.*
    if [ -f "$trimmed" ]; then
        basename_no_ext=$(basename "$trimmed" .lrup.trimmed)
        cnf="$CNF_DIR/${basename_no_ext}.cnf"
        no_del="tmp/rank_${RANK}/${basename_no_ext}.no_deletions"
        output="$RESULT_DIR/group_${RANK}/${basename_no_ext}.starkunsat_input"

        echo "Processing file: $trimmed" | tee -a "$LOG_FILE"

        if [ ! -f "$cnf" ]; then
            echo "SKIP: no CNF found for $trimmed (expected $cnf)" | tee -a "$LOG_FILE"
            continue
        fi

        TIME_LOG="tmp/rank_${RANK}/time_${RANK}_${basename_no_ext}.log"

        # Step 1: remove deletions and remap single-hint re-derivations
        /usr/bin/time -v -o "$TIME_LOG" \
            timeout 1200 python3 "$SCRIPT_DIR/remove_deletions.py" "$trimmed" "$no_del" \
            2>>"$LOG_FILE"
        RD_EXIT=$?
        echo "remove_deletions exited with code: $RD_EXIT" | tee -a "$LOG_FILE"

        if [ -f "$TIME_LOG" ]; then
            MAX_MEM=$(grep "Maximum resident set size" "$TIME_LOG" | awk '{print $6}')
            ELAPSED_TIME=$(grep "Elapsed (wall clock) time" "$TIME_LOG" | awk '{print $8}')
            echo "remove_deletions peak memory: ${MAX_MEM} KB ($(echo "scale=2; $MAX_MEM/1024/1024" | bc) GB)" | tee -a "$LOG_FILE"
            echo "remove_deletions elapsed time: $ELAPSED_TIME" | tee -a "$LOG_FILE"
        fi
        rm -f "$TIME_LOG"

        if [ $RD_EXIT -eq 124 ]; then
            echo "TIMEOUT: remove_deletions for $trimmed exceeded 1200 seconds" | tee -a "$LOG_FILE"
            rm -f "$no_del"
            continue
        elif [ $RD_EXIT -ne 0 ]; then
            echo "WARNING: remove_deletions failed for $trimmed with exit code $RD_EXIT" | tee -a "$LOG_FILE"
            rm -f "$no_del"
            continue
        fi

        # Step 2: combine CNF with processed proof
        /usr/bin/time -v -o "$TIME_LOG" \
            timeout 1200 python3 "$SCRIPT_DIR/combine_cnf.py" "$cnf" "$no_del" -o "$output" \
            2>>"$LOG_FILE"
        CC_EXIT=$?
        echo "combine_cnf exited with code: $CC_EXIT" | tee -a "$LOG_FILE"

        if [ -f "$TIME_LOG" ]; then
            MAX_MEM=$(grep "Maximum resident set size" "$TIME_LOG" | awk '{print $6}')
            ELAPSED_TIME=$(grep "Elapsed (wall clock) time" "$TIME_LOG" | awk '{print $8}')
            echo "combine_cnf peak memory: ${MAX_MEM} KB ($(echo "scale=2; $MAX_MEM/1024/1024" | bc) GB)" | tee -a "$LOG_FILE"
            echo "combine_cnf elapsed time: $ELAPSED_TIME" | tee -a "$LOG_FILE"
        fi
        rm -f "$TIME_LOG"

        if [ $CC_EXIT -eq 124 ]; then
            echo "TIMEOUT: combine_cnf for $trimmed exceeded 1200 seconds" | tee -a "$LOG_FILE"
            rm -f "$output"
        elif [ $CC_EXIT -ne 0 ]; then
            echo "WARNING: combine_cnf failed for $trimmed with exit code $CC_EXIT" | tee -a "$LOG_FILE"
            rm -f "$output"
        else
            echo "  -> $output" | tee -a "$LOG_FILE"
        fi

        rm -f "$no_del"
        rm -f core.*
    fi
done

EXIT_CODE=$?
echo "trimmed-to-input completed with exit code: $EXIT_CODE at $(date)" | tee -a "$LOG_FILE"
exit $EXIT_CODE
