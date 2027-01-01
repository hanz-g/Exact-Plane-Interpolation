import EPIPaperILocalCarrier
import EPIPaperILocalColumns

/-! The columns vary in finite spans even when the shear and determinant are chosen separately for every parameter. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}

namespace Binary
open Polynomial
variable (r : PowerSeries K) (a : ℕ) (T : Submodule K (Binary K))

theorem const_scalar (t : K) (p : Binary K) : C (PowerSeries.C t) * p = t • p := by
  rw [Algebra.smul_def,Polynomial.algebraMap_apply,PowerSeries.algebraMap_apply]
  rfl

theorem root_carrier :
    ∃ V : Submodule K (Binary K), V.FG ∧ ∀ t : K, root r t ∈ V := by
  let b := C PowerSeries.X * (X-C r)
  refine ⟨(K ∙ b) ⊔ (K ∙ (1 : Binary K)),
    (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _),?_⟩
  intro t
  rw [root,← map_neg PowerSeries.C,← mul_one (C (PowerSeries.C (-t))),const_scalar]
  exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem columns_carrier (G : Submodule K (PowerSeries K)) (g : G.FG) :
    ∃ V : Submodule K (Binary K), V.FG ∧
      ∀ (t : K) (d h : PowerSeries K), d ∈ G → h ∈ G → first r t d ∈ V ∧ second r t h ∈ V := by
  obtain ⟨W,w,l⟩ := root_carrier r
  let M := G.map (Polynomial.CAlgHom (R:=K) (A:=PowerSeries K)).toLinearMap
  have m : M.FG := g.map _
  refine ⟨(K ∙ (X-C r)) ⊔ (M*W),(Submodule.fg_span_singleton _).sup (m.mul w),?_⟩
  intro t d h x y
  have mul {z : PowerSeries K} (v : z ∈ G) : C z * root r t ∈ M*W :=
    Submodule.mul_mem_mul (show C z ∈ M from ⟨z,v,rfl⟩) (l t)
  refine ⟨Submodule.mem_sup_right (mul x),?_⟩
  rw [second,const_scalar]
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) (mul y)

end Binary

end
end EPI.MovingZero
