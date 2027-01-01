import EPIPaperIMarkedSmoothAugment

/-! Projection away from the chosen coordinate gives a uniform residual column. -/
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

def kill (P : Type*) [CommRing P] (i : ι) : (ι → P) →ₗ[P] (ι → P) where
  toFun x j := if j = i then 0 else x j
  map_add' x y := by funext j; by_cases h : j = i <;> simp [h]
  map_smul' c x := by funext j; by_cases h : j = i <;> simp [h]

variable {i : ι}

structure Retraction (A : Matrix κ ι P) (i : ι) (B : (κ → P) →ₗ[P] (ι → P)) : Prop where
  zero : ∀ y, B y i = 0
  left : ∀ x, x i = 0 → B (A *ᵥ x) = x

theorem retract (s : Function.Surjective ρ) (u : ∀ x, ρ x ≠ 0 → IsUnit x)
    (h : Pivot (A.map ρ) i) :
    ∃ B : (κ → P) →ₗ[P] (ι → P), Retraction A i B := by
  obtain ⟨L,r⟩ := split_augmented s u h
  refine ⟨(kill P i).comp (L.comp (pad _ P)),fun y => ?_,fun x e => ?_⟩
  · simp [kill]
  have k : pad _ P (A *ᵥ x) = augmented A i x := by
    funext j
    cases j with
    | none => exact e.symm
    | some _ => rfl
  rw [LinearMap.comp_apply,LinearMap.comp_apply,k,r]
  funext j
  by_cases b : j = i
  · subst j
    simp [kill,e]
  simp [kill,b]

variable {B : (κ → P) →ₗ[P] (ι → P)}

omit [Fintype κ] in
theorem Retraction.column (h : Retraction A i B) :
    ∃ z, z i = 1 ∧ B (A *ᵥ z) = 0 := by
  let e := (Pi.single i 1 : ι → P)
  refine ⟨e-B (A *ᵥ e),?_,?_⟩
  · rw [Pi.sub_apply,h.zero,sub_zero]
    exact Pi.single_eq_same ..
  rw [mulVec_sub,map_sub,h.left _ (h.zero _),sub_self]

end
end EPI.Incidence.Coble.MarkedSmooth
