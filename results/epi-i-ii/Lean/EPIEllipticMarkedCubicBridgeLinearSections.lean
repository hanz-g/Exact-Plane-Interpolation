import EPIEllipticMarkedCubicTwoEvaluations

/-! Normalization sequence for multidegree (1,0). The old line interpolates the two errors independently. Restriction to the constant on the bridge identifies the kernel with the ground field. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable (a : Bool → K)

def jump : (BinaryForm K 1 × K) →ₗ[K] (Bool → K) where
  toFun v := endpoints v.1 - v.2 • a
  map_add' v w := by simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]; abel
  map_smul' c v := by simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_sub,smul_assoc,
    RingHom.id_apply]

theorem jump_surjective : Function.Surjective (jump a) := by
  intro x
  refine ⟨(endpoints.symm x,0),?_⟩
  change endpoints (endpoints.symm x) - (0:K) • a = x
  rw [LinearEquiv.apply_symm_apply,zero_smul,sub_zero]

theorem mem_jump {v : BinaryForm K 1 × K} :
    v ∈ LinearMap.ker (jump a) ↔ ∀ b, endpoint v.1 b = v.2 * a b := by
  rw [LinearMap.mem_ker]
  change endpoints v.1 - v.2 • a = 0 ↔ _
  rw [sub_eq_zero]
  exact funext_iff

def bridgeEval : LinearMap.ker (jump a) ≃ₗ[K] K where
  toFun v := v.val.2
  invFun c := ⟨(interpolate (c • a),c),(mem_jump a).mpr fun b =>
    congrFun (ends_interpolate (c • a)) b⟩
  left_inv v := by
    apply Subtype.ext
    refine Prod.ext (linear_ext ?_) rfl
    intro b
    exact (congrFun (ends_interpolate (v.val.2 • a)) b).trans ((mem_jump a).mp v.property b).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bridge_kernel_dimension :
    Module.finrank K (LinearMap.ker (jump a)) = 1 := by
  rw [← (bridgeEval a).symm.finrank_eq,Module.finrank_self]

end
end EPI.Elliptic.MarkedCubic
