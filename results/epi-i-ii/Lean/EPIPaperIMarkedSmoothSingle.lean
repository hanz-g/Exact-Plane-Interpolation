import EPIPaperIMarkedSmoothComplement

/-! Every entry of the residual column is a linear combination of maximal minors. -/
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

variable {i : ι} {B : (κ → P) →ₗ[P] (ι → P)}

def extractor (A : Matrix κ ι P) (i : ι) (B : (κ → P) →ₗ[P] (ι → P))
    (j : κ) : (κ → P) →ₗ[P] (ι → P) :=
  B + (LinearMap.single P (fun _ : ι => P) i).comp
    ((LinearMap.proj j).comp (LinearMap.id - A.mulVecLin.comp B))

theorem Retraction.entries (h : Retraction A i B) {z : ι → P}
    (v : B (A *ᵥ z) = 0) (j : κ) : (A *ᵥ z) j ∈ maximal A := by
  classical
  let L := extractor A i B j
  let T := LinearMap.toMatrix' L * A
  have e (x) : T *ᵥ x = L (A *ᵥ x) := by
    unfold T
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  have r : ∀ x, x i = 0 → T *ᵥ x = x := by
    intro x hx
    rw [e]
    change B (A *ᵥ x) + Pi.single i ((A *ᵥ x - A *ᵥ B (A *ᵥ x)) j) = x
    rw [h.left x hx,sub_self,Pi.zero_apply,Pi.single_zero,add_zero]
  have k := one_column T i z r
  rw [e] at k
  have b : L (A *ᵥ z) i = (A *ᵥ z) j := by
    change (B (A *ᵥ z) + Pi.single i ((A *ᵥ z - A *ᵥ B (A *ᵥ z)) j) : ι → P) i = _
    rw [v,mulVec_zero,sub_zero,zero_add,Pi.single_eq_same]
  rw [← b,← k]
  exact Ideal.mul_mem_left _ _ (combine A (LinearMap.toMatrix' L))

end
end EPI.Incidence.Coble.MarkedSmooth
