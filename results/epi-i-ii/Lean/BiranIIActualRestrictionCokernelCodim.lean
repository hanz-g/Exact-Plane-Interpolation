import BiranIIAdjacent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

/-! The true restriction cokernel dimension follows from the target
dimension and exact image identity. This is the signed defect
a+β−γ without truncated natural subtraction. It applies to the
real restriction map, not a replacement matrix. -/
namespace BiranII.ActualRestrictionCokernelCodim
open LinearMap
set_option autoImplicit false
noncomputable section
universe u v w
variable {k : Type u} [Field k]
variable {V : Type v} {W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem actual_restriction_cokernel_codim
    (res : V →ₗ[k] W) (ki T β γ : ℕ)
    (hTarget : Module.finrank k W = ki+1)
    (hImage : Module.finrank k (LinearMap.range res) + β + T =
      BiranII.tri (ki+1) + γ) :
    (Module.finrank k (W ⧸ LinearMap.range res) : ℤ) =
      (T : ℤ) - BiranII.tri ki + β - γ := by
  let _ : Module.Finite k W := Module.finite_of_finrank_pos (by omega)
  have hQ := (LinearMap.range res).finrank_quotient_add_finrank
  have hTri := BiranII.tri_step ki
  omega

end
end BiranII.ActualRestrictionCokernelCodim
