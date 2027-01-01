import BiranIISmoothIdeal
import BiranIIClosedAffine
import BiranIIMVSmooth
import BiranIIExteriorDeriv

/-! Finite gluing on an actual smooth affine chart over the original field.
The first statement applies directly to the local orders computation.
The second eliminates the tangent test on standard smooth surface charts.
The vector space may be the restriction of sections from any proper surface. -/
namespace BiranII
open Module
noncomputable section
universe u
variable {K A : Type u} {ι V : Type*} [Field K] [CharZero K] [CommRing A]
  [Algebra K A] [AddCommGroup V] [Module K V]
  [IsDomain A] [Fintype ι] [FiniteDimensional K V]

variable [IsAlgClosed K] [Algebra.FiniteType K A]

section
variable [Algebra.FormallySmooth K A]

theorem mv_affine_gluing (C : V →ₗ[K] A) (u : A →ₐ[K] K) (n : ι → ℕ)
    {k : ℕ} {χ : ℤ} (dim : ∀ z : A →ₐ[K] K, dimensionTwo z)
    (hχ : χ ≤ (finrank K V : ℤ)) (hc : critical (jetLength n) k)
    (q : ι → K × K) (hi : planeDim n q k = 0) (hb : planeExact n q (k+1))
    (ho : (finrank K (fatAt id C u k) : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < jetLength n →
      (finrank K (fatAt id C u (k+1)) : ℤ) = max (χ - tri (k+1)) 0) :
    principalOn (chartEval id) (fun x : ι → A →ₐ[K] K => Function.Injective x ∧
      (finrank K (fatAtMany id C n x) : ℤ) = max (χ - jetLength n) 0) := by
  exact smooth_ideal_gluing C u n ((mv_smooth_iff K A).mpr inferInstance) dim
    (mark_separates (K := K)) hχ hc q hi hb ho ho'

end

section
variable [Algebra.IsStandardSmoothOfRelativeDimension 2 K A]

theorem mv_standard_gluing (C : V →ₗ[K] A) (u : A →ₐ[K] K) (n : ι → ℕ)
    {k : ℕ} {χ : ℤ}
    (hχ : χ ≤ (finrank K V : ℤ)) (hc : critical (jetLength n) k)
    (q : ι → K × K) (hi : planeDim n q k = 0) (hb : planeExact n q (k+1))
    (ho : (finrank K (fatAt id C u k) : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < jetLength n →
      (finrank K (fatAt id C u (k+1)) : ℤ) = max (χ - tri (k+1)) 0) :
    principalOn (chartEval id) (fun x : ι → A →ₐ[K] K => Function.Injective x ∧
      (finrank K (fatAtMany id C n x) : ℤ) = max (χ - jetLength n) 0) := by
  let _ : Algebra.IsStandardSmooth K A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 2
  exact mv_affine_gluing C u n (ex_tangent (K := K)) hχ hc q hi hb ho ho'

end
end
end BiranII
