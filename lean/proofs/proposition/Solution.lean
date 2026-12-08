-- trureturing-ref: 6c7958c1a9364a81a5d84f1ec67bd3484a2915ea
import Target
import D5.S3.QuadraticForms.EvolutionAlgebras.MaximalIdealReductionRefutation

open D5.S3.QuadraticForms.EvolutionAlgebras

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro reconstruct
  apply MaximalIdealReductionRefutation.result
  intro R _ A B fibers
  exact reconstruct R
    ⟨A.mul, A.basis, A.natural, A.perfect⟩
    ⟨B.mul, B.basis, B.natural, B.perfect⟩
    fibers
