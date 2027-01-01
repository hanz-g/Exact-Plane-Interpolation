import BiranIISections
import BiranIIIdealGluing
import BiranIICoordinates

/-! Biran-type replacement measured in the space of rational sections
    satisfying the nonmoving local regularity conditions W. -/
namespace BiranII
open Module
noncomputable section
variable {K A L U ι : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Field L] [Algebra K L] [Algebra A L] [IsFractionRing A L] [IsScalarTower K A L]
    [Fintype ι] [Nonempty ι] (ev : U → A →ₐ[K] K) (W : Submodule K L)
    [FiniteDimensional K (oldSpace (A := A) W)]
    (u : U) (n : ι → ℕ) {k : ℕ} {χ : ℤ}

theorem upstairs_gluing (c : LocalCoordinates K A)
    (h : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (hχ : χ ≤ (finrank K (oldSpace (A := A) W) : ℤ))
    (hc : critical (jetLength n) k)
    (q : ι → K × K) (hi : planeDim n q k = 0) (hb : planeExact n q (k+1))
    (ho : (finrank K (upstairs ev W (fun _ : Unit => k) (fun _ => u)) : ℤ) =
      max (χ - tri k) 0)
    (ho' : tri k < jetLength n →
      (finrank K (upstairs ev W (fun _ : Unit => k+1) (fun _ => u)) : ℤ) =
        max (χ - tri (k+1)) 0) :
    principalOn (chartEval ev) (fun x : ι → U => Function.Injective x ∧
      (finrank K (upstairs ev W n x) : ℤ) = max (χ - jetLength n) 0) := by
  let T := toFrame c ev h
  have ht : ∀ z, cotangentSpan T (ev z) := local_span c ev h
  simp only [centre_dimension ev W T ht] at ho ho'
  simp only [section_dimension ev W T ht]
  exact ideal_gluing ev (oldSpace (A := A) W).subtype u n T h ht hχ hc q hi hb ho ho'

end
end BiranII
