import EPIPaperISeamGeometry
import EPIAlphaOriginalSecondCentralUnion

/-! Cut the two components of a central fibre by the same strict transform, retaining the scheme structure at the seam. -/
namespace EPI.Incidence.Coble.SpecialUnion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
universe u
variable {X Y : Scheme.{u}} {D O E : X.IdealSheafData}

theorem modular (D O E : X.IdealSheafData) :
    (D ⊔ O) ⊓ (D ⊔ E) = D ⊔ ((D ⊔ O) ⊓ E) := by
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [ideal_inf,ideal_sup,Pi.inf_apply,Pi.sup_apply]
  rw [inf_comm,sup_inf_assoc_of_le _ le_sup_left,inf_comm (E.ideal U)]

theorem cut (reg : (D ⊔ O).colon E = D ⊔ O) (c : E.IsEffectiveCartier) :
    (D ⊔ O) ⊓ (D ⊔ E) = D ⊔ O * E := by
  rw [modular,inf_eq_colon_mul _ _ c.locallyPrincipal,reg]
  have s : (D ⊔ O) * E = D * E ⊔ O * E :=
    (gc_mul_colon E).l_sup
  have k : D * E ≤ D := fun _ => Ideal.mul_le_left
  rw [s,← sup_assoc,sup_eq_left.mpr k]

theorem ker_colon (p : Y ⟶ X) (h : (E.comap p).IsEffectiveCartier) :
    p.ker.colon E = p.ker := by
  apply le_antisymm _ (le_colon _ _)
  have r := (colon_mul_le p.ker E)
  rw [le_ker_iff_comap_eq_bot,comap_mul] at r
  rw [le_ker_iff_comap_eq_bot]
  apply h.mul_left_cancel
  rw [mul_comm,r]
  symm
  apply eq_bot_iff.mpr
  exact fun _ => Ideal.mul_le_right

end
end EPI.Incidence.Coble.SpecialUnion
