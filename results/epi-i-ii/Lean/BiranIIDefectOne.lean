import BiranIIDefectCosts
import BiranIIIdealGluing

/-! The upper part of (3.1) with a single arbitrary twist and with
    arbitrary inner defects. No condition on the Euler characteristic. -/
namespace BiranII
open Module
noncomputable section
variable {K A V U ι : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Fintype ι] [FiniteDimensional K V]
  (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A)
  (T : Frame K A) (u : U) (n : ι → ℕ) (p : ι → K × K) (k : ℕ)

def leftCharge (n : ι → ℕ) (p : ι → K × K) (k : ℕ) : ℤ :=
  (bubbleExcess n p k : ℤ) - ((jetLength n : ℤ) - tri k)

theorem single_defect [CharZero K] (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) (hp : Function.Injective p) :
    principalOn (chartEval ev) (fun x : ι → U => Function.Injective x ∧
      (finrank K (fatAtMany ev C n x) : ℤ) ≤
        max ((finrank K (fatAt ev C u k) : ℤ) + leftCharge n p k)
          ((finrank K (fatAt ev C u (k+1)) : ℤ) + planeDim n p k)) := by
  have he := fun z => cotangent_euler T _ (ht z)
  obtain ⟨P,hP,hx⟩ := chart_collision T ev C u n sep p hp (k+1)
  refine ⟨P,hP,fun x h => ⟨(hx x h).1,?_⟩⟩
  have e := (Int.ofNat_le.mpr (hx x h).2).trans
    (defect_estimate (chartSymbol T ev C u) n p k)
  rw [chart_ker_is_fat ev C T he,flag_is_fat ev C T u (he u),
    flag_is_fat ev C T u (he u)] at e
  unfold leftCharge
  omega

end
end BiranII
