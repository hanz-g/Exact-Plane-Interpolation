import EPIPaperIEulerSeam

/-! Every rational component contributes exactly one in its given ground structure. -/
namespace EPI.Incidence.Coble.CurveEuler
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
open EPI.Incidence.Coble.TwoBranches
open Scheme.Modules

open CategoryTheory CategoryTheory.Limits
variable [X.Over (Spec (.of K))]
variable {M N : X.Modules} {a b c : ℤ} {d : ℕ}

theorem rational_value (f : Y ⟶ X) [IsClosedImmersion f] (e : Y ≅ Line K)
    (w : f ≫ X ↘ Spec (.of K) = e.hom ≫ ProjCoordinates.ground K 1) :
    Value K f.ker.pushforwardSubscheme 2 1 := by
  have u : (e.inv ≫ f) ≫ X ↘ Spec (.of K) = ProjCoordinates.ground K 1 := by
    rw [Category.assoc, w, Iso.inv_hom_id_assoc]
  have v := (line_value _ u).weaken (show 1 ≤ 2 by decide)
  rw [Scheme.Hom.ker_comp_of_isIso] at v
  exact v

end
end EPI.Incidence.Coble.CurveEuler
