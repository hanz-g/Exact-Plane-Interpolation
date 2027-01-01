import EPIPaperIMarkedSmoothIndependent

/-! A matrix identity retains the residual column after every change of ring. -/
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

variable {B : (κ → P) →ₗ[P] (ι → P)} {i : ι} {z : ι → P}

omit [Fintype κ] [DecidableEq ι] in
theorem Retraction.projector (h : Retraction A i B) (p : z i = 1)
    (v : B (A *ᵥ z) = 0) (x : ι → P) : B (A *ᵥ x) = x - x i • z := by
  have r := h.left (x - x i • z) (by rw [Pi.sub_apply,Pi.smul_apply,p,smul_eq_mul,mul_one,sub_self])
  rwa [mulVec_sub,mulVec_smul,map_sub,map_smul,v,smul_zero,sub_zero] at r

variable [DecidableEq κ]

theorem Retraction.matrix (h : Retraction A i B) (p : z i = 1)
    (v : B (A *ᵥ z) = 0) :
    LinearMap.toMatrix' B * A = 1 - Matrix.of (fun j k => if k = i then z j else 0) := by
  ext j k
  have q := congrFun (h.projector p v (Pi.single k 1)) j
  rw [mulVec_single_one] at q
  have u : (LinearMap.toMatrix' B * A) j k = B (A.col k) j := by
    rw [← LinearMap.toMatrix'_mulVec B (A.col k)]
    rfl
  rw [u,q]
  simp [Pi.single_apply,Matrix.one_apply,eq_comm]
  split <;> rfl

end
end EPI.Incidence.Coble.MarkedSmooth
