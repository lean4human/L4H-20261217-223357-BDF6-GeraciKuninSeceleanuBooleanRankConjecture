-- trureturing-ref: ca864efea1142a9961d2a449f206afb522cb2be9
import Target
import D5.S3.LinearAlgebra.Matrix.GeraciBooleanRankRefutation

-- The Trureturing refutation is in GeraciBooleanRankRefutation.lean, lines 198–272.
-- The Boolean rank, original-column count, and terminal reduction unfold to the same definitions.
theorem wishpool_disproof : ¬ wishpool_target_prop :=
  D5.S3.LinearAlgebra.Matrix.GeraciBooleanRankRefutation.refutation
