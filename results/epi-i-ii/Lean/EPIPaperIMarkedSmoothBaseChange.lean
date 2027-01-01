import EPIPaperIMarkedSmoothProjector

/-! After arbitrary scalar change a kernel vector is determined by one coordinate, even for a nonflat change. -/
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

omit [Fintype κ] in
theorem eval_projector (σ : P →+* Q) (i : ι) (z : ι → P) (x : ι → Q) :
    σ.mapMatrix (1 - Matrix.of (fun j k => if k = i then z j else 0)) *ᵥ x =
      x - x i • (σ ∘ z) := by
  rw [map_sub,map_one,sub_mulVec,one_mulVec]
  congr 1
  funext j
  rw [mulVec,dotProduct,Finset.sum_eq_single i]
  · change σ (if i = i then z j else 0) * x i = x i * σ (z j)
    rw [ite_eq_left rfl,mul_comm]
  · intro k _ m
    change σ (if k = i then z j else 0) * x k = 0
    rw [ite_eq_right m,map_zero,zero_mul]
  · simp

theorem Retraction.base (h : Retraction A i B) (p : z i = 1)
    (v : B (A *ᵥ z) = 0) (σ : P →+* Q) {x : ι → Q} (r : A.map σ *ᵥ x = 0) :
    x = x i • (σ ∘ z) := by
  classical
  apply sub_eq_zero.mp
  rw [← eval_projector,← h.matrix p v]
  change (LinearMap.toMatrix' B * A).map σ *ᵥ x = 0
  rw [Matrix.map_mul,← mulVec_mulVec,r,mulVec_zero]

end
end EPI.Incidence.Coble.MarkedSmooth
