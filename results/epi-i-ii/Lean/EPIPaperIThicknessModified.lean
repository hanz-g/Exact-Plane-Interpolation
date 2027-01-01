import EPIPaperIThicknessPullback

/-! Transfer the projective and flat strict-transform model to the subscheme of its actual kernel. -/
namespace EPI.Incidence.Coble.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
variable {I J : X.IdealSheafData} {x : X}
open EPI.Incidence.Coble.TwoBranches
open IsLocalRing
open scoped nonZeroDivisors
variable {D O E : X.IdealSheafData}

open EPI.Incidence.Coble.Hypersurface (principal)
variable {p : X ⟶ SpecOf (PowerSeries K)}

open EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.PlaneBase (ofRing)

open EPI.Incidence.Coble.ModifiedFamily (modified Model)
open EPI.Incidence.Coble.ModifiedChart (residual)

theorem modified_map (c : ModifiedFamily.Model J D p) :
    IsProper (modified J D ≫ J.blowupToBase ≫ p) ∧ Flat (modified J D ≫ J.blowupToBase ≫ p) := by
  rw [c.commutes]
  exact ⟨c.proper,c.flat⟩

theorem subscheme_map (c : ModifiedFamily.Model J D p) :
    IsProper (baseMap (residual J D) (J.blowupToBase ≫ p)) ∧
      Flat (baseMap (residual J D) (J.blowupToBase ≫ p)) := by
  have := c.closed
  exact transfer (modified J D) rfl (modified_map c).1 (modified_map c).2

end
end EPI.Incidence.Coble.Thickness
