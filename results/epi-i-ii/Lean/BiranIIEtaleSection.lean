import BiranIIEtalePoint
import BiranIIUpstairs

/-! One chart, rational sections, and the infinitesimal lifting criterion.
    No a priori choice of regular partial differentiation operators. -/
namespace BiranII
open Module
noncomputable section
universe v
variable {K A : Type v} {L U ι : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Field L] [Algebra K L] [Algebra A L] [IsFractionRing A L] [IsScalarTower K A L]
    [Fintype ι] [Nonempty ι] (ev : U → A →ₐ[K] K) (W : Submodule K L)
    [FiniteDimensional K (oldSpace (A := A) W)]
    (u : U) (n : ι → ℕ) {k : ℕ} {χ : ℤ}

theorem etale_gluing {a b : A} (e : etaleCoordinates K a b)
    (h : ∀ d, (∀ z, ev z d = 0) → d = 0)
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
  obtain ⟨c,_,_⟩ := chart_of_etale e
  exact upstairs_gluing ev W u n c h hχ hc q hi hb ho ho'

end
end BiranII
