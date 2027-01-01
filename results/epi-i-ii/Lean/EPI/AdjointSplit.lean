import EPI.AdjointColon

/-! Two systems of orders whose products land in the original ideal bound
the dimension of every possible obstruction. Add the annihilating curve to both. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable (φ : R K →ₗ[K] K)

theorem split [Module.Finite K (AlgebraOf φ)] (A B : Ideal (R K))
    (p : ∀ u ∈ A, ∀ v ∈ B, φ (u*v) = 0) :
    colength (radical φ) ≤ colength (radical φ ⊔ A) + colength (radical φ ⊔ B) := by
  have c := quotient_dim (radical φ) A
  have d := quotient_dim (radical φ) B
  have e := orthogonal φ (A.restrictScalars K) (B.restrictScalars K) p
  omega

theorem trace_bound [Module.Finite K (AlgebraOf φ)] (A B : Ideal (R K))
    [Module.Finite K (R K ⧸ A)] [Module.Finite K (R K ⧸ B)]
    (p : ∀ u ∈ A, ∀ v ∈ B, φ (u*v) = 0) (e : f ∈ radical φ) :
    colength (radical φ) ≤ colength (traceIdeal A f) + colength (traceIdeal B f) := by
  let _ : Module.Finite K (R K ⧸ traceIdeal A f) := cofinite (A:=A) le_sup_left
  let _ : Module.Finite K (R K ⧸ traceIdeal B f) := cofinite (A:=B) le_sup_left
  have y : Ideal.span {f} ≤ radical φ := fun _ h => Ideal.mem_of_dvd _ (Ideal.mem_span_singleton.mp h) e
  exact (split φ A B p).trans <| Nat.add_le_add
    (shorter (sup_le le_sup_right (y.trans le_sup_left) : traceIdeal A f ≤ radical φ ⊔ A))
    (shorter (sup_le le_sup_right (y.trans le_sup_left) : traceIdeal B f ≤ radical φ ⊔ B))

end
end EPI.Adjoint
