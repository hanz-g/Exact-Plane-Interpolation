import EPIPaperIMarkedSmoothLeftInverse

/-! Adjoining a single pivot row to a rectangular matrix with one-dimensional kernel on the closed fiber. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

open Matrix
variable [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {A : Matrix κ ι P} {ρ : P →+* K}

omit [DecidableEq ι] [Fintype κ] in
def augmented (A : Matrix κ ι P) (i : ι) : (ι → P) →ₗ[P] (Option κ → P) where
  toFun x j := j.elim (x i) (A *ᵥ x)
  map_add' x y := by
    funext j
    cases j <;> simp [mulVec_add]
  map_smul' c x := by
    funext j
    cases j <;> simp [mulVec_smul]

def Pivot (A : Matrix κ ι K) (i : ι) : Prop :=
  ∀ x, x i = 0 → A *ᵥ x = 0 → x = 0

variable {i : ι}

omit [DecidableEq ι] in
theorem split_augmented (s : Function.Surjective ρ) (u : ∀ x, ρ x ≠ 0 → IsUnit x)
    (h : Pivot (A.map ρ) i) :
    ∃ L : (Option κ → P) →ₗ[P] (ι → P), ∀ x, L (augmented A i x) = x := by
  refine split_injection (augmented A i) (augmented (A.map ρ) i) s u ?_ ?_
  · intro x
    funext j
    cases j with
    | none => rfl
    | some y => exact congrFun (MarkedSlice.mulVec_map ρ A x) y
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro x hx
  have r := LinearMap.mem_ker.mp hx
  exact h x (congrFun r none) (funext fun j => congrFun r (some j))

end
end EPI.Incidence.Coble.MarkedSmooth
