import EPIOrdinarySurfaceGeometry
import TauCeti.AlgebraicGeometry.Blowup.Modification

/-! Nonemptiness of the blowup itself suffices for the integral blowup lemma -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}
theorem support_of_cartier_comap [IsIntegral X] (I : X.IdealSheafData) (p : Y ⟶ X)
    (x : Y) (e : (I.comap p).IsEffectiveCartier) : I.support ≠ ⊤ := by
  intro h
  rw [support_eq_top_iff.mp h,comap_bot] at e
  have eq : (⊥ : Y.IdealSheafData) = ⊤ :=
    e.mul_left_cancel (by simp)
  have := congrArg (fun A : Y.IdealSheafData => A.stalkIdeal x) eq
  rw [stalkIdeal_bot,stalkIdeal_top] at this
  exact bot_ne_top this

theorem support_of_point [IsIntegral X] (I : X.IdealSheafData) (x : I.blowup) :
    I.support ≠ ⊤ :=
  support_of_cartier_comap I I.blowupToBase x I.isEffectiveCartier_comap_blowupToBase

theorem integral_of_point [IsIntegral X] (I : X.IdealSheafData) (x : I.blowup) :
    IsIntegral I.blowup :=
  isIntegral_blowup (support_of_point I x)

theorem total_cartier [IsIntegral X] [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (x : I.blowup) {D : X.IdealSheafData} (d : D.IsEffectiveCartier) :
    (D.comap I.blowupToBase).IsEffectiveCartier := by
  have := integral_of_point I x
  have := I.isModification_blowupToBase_of_irreducibleSpace (support_of_point I x)
  exact d.comap_of_isDominant I.blowupToBase

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
