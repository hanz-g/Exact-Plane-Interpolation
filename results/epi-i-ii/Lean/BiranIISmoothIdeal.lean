import BiranIILocalizeSection

/-! Smooth affine two-dimensional outer chart: no choice of an etale
    parametrization is an input to adjacent gluing. -/
namespace BiranII
open Module
noncomputable section
universe u
variable {K A : Type u} {ι V : Type*} [Field K] [CharZero K] [CommRing A]
  [Algebra K A] [AddCommGroup V] [Module K V]
  [IsDomain A] [Fintype ι] [FiniteDimensional K V]

theorem smooth_ideal_gluing (C : V →ₗ[K] A) (u : A →ₐ[K] K) (n : ι → ℕ)
    {k : ℕ} {χ : ℤ} (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z)
    (h : ∀ a, (∀ z : A →ₐ[K] K, z a = 0) → a = 0)
    (hχ : χ ≤ (finrank K V : ℤ)) (hc : critical (jetLength n) k)
    (q : ι → K × K) (hi : planeDim n q k = 0) (hb : planeExact n q (k+1))
    (ho : (finrank K (fatAt id C u k) : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < jetLength n →
      (finrank K (fatAt id C u (k+1)) : ℤ) = max (χ - tri (k+1)) 0) :
    principalOn (chartEval id) (fun x : ι → A →ₐ[K] K => Function.Injective x ∧
      (finrank K (fatAtMany id C n x) : ℤ) = max (χ - jetLength n) 0) := by
  obtain ⟨c,hc',hT⟩ := smooth_open u sm dim
  obtain ⟨L⟩ := hT (Localization.Away c)
  exact affine_local_gluing _ c C u n L hc' h hχ hc q hi hb ho ho'

end
end BiranII
