# A lower bound of 46,135 for superpermutations on eight symbols

Osman Kaan Cesur • Independent Researcher • v1.1 • 22 December 2026

The entry theorem is AlmanacSubmission.lower_eight, of type Almanac.LowerBoundAt 8 46135. The proof uses 96 compiler-assisted evaluations. The result is subject to native compilation and manual Almanac review. No endorsement or official acceptance is implied.

Extract this entire source tree with no additional parent directory in the project. Use the toolchain and manifest here, then run the following in the project root.

    lake build AlmanacSolution
    printf 'import AlmanacSolution\n#print axioms AlmanacSubmission.lower_eight\n' > ../Inspect46135.lean
    lake env lean ../Inspect46135.lean

The versioned paper in paper/ describes the multiplier-70 proof. The verification supplement contains the receipts and independent data checks. It is separate from this Lake project.

The project and paper were developed with substantial OpenAI assistance spanning research, implementation, computation, review and writing. See the paper and the supplement for details. Original project software is MIT licensed. Read NOTICE.md for upstream attributions and terms.
