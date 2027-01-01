import EPIPaperISexticOriginalCobleOppositeParity

/-! The two exact linear factors of the original ruling substitution,
valid after any actual coefficient extension. At a chosen completed
root ψ²=z these are the manuscript e′ and f′ formulas. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open Polynomial
set_option autoImplicit false
universe u w
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private theorem opposite_expand_original :
    expand K 2 (originalCobleOppositeEven K) +
      X*expand K 2 (originalCobleOppositeOdd K) = (originalCobleEulerAllBranchPolynomial K)^2 := by
  apply Polynomial.funext
  intro r
  simp only [eval_add,eval_mul,eval_X,expand_eval,eval_pow]
  exact (originalCobleOpposite_parity K r).symm

theorem originalCobleOpposite_parity_aeval {L : Type w} [CommRing L] [Algebra K L] (ψ : L) :
    (Polynomial.aeval ψ (originalCobleEulerAllBranchPolynomial K))^2 =
      Polynomial.aeval (ψ^2) (originalCobleOppositeEven K) +
        ψ * Polynomial.aeval (ψ^2) (originalCobleOppositeOdd K) := by
  simpa only [map_add,map_mul,map_pow,Polynomial.aeval_X,expand_aeval] using
    (congrArg (Polynomial.aeval ψ) (opposite_expand_original K)).symm

theorem originalCobleOpposite_exact_linear_factors {L : Type w} [CommRing L] [Algebra K L]
    (ψ y : L) :
    let A := Polynomial.aeval (ψ^2) (originalCobleOppositeEven K)
    let B₁ := Polynomial.aeval (ψ^2) (originalCobleOppositeOdd K)
    let S₀ := A+y*B₁
    let S₁ := ψ^2*B₁+y*A
    S₁-ψ*S₀ = (Polynomial.aeval (-ψ) (originalCobleEulerAllBranchPolynomial K))^2*(y-ψ) ∧
    S₁+ψ*S₀ = (Polynomial.aeval ψ (originalCobleEulerAllBranchPolynomial K))^2*(y+ψ) := by
  let A := Polynomial.aeval (ψ^2) (originalCobleOppositeEven K)
  let B₁ := Polynomial.aeval (ψ^2) (originalCobleOppositeOdd K)
  have hp : (Polynomial.aeval ψ (originalCobleEulerAllBranchPolynomial K))^2 = A+ψ*B₁ :=
    originalCobleOpposite_parity_aeval K ψ
  have hm : (Polynomial.aeval (-ψ) (originalCobleEulerAllBranchPolynomial K))^2 = A+(-ψ)*B₁ := by
    simpa only [neg_sq] using originalCobleOpposite_parity_aeval K (-ψ)
  change (ψ^2*B₁+y*A)-ψ*(A+y*B₁) = _ ∧ (ψ^2*B₁+y*A)+ψ*(A+y*B₁) = _
  rw [hm,hp]
  constructor <;> ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
