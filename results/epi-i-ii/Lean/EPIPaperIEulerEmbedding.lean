import EPIPaperIEulerLine

/-! Pass cohomological values through an arbitrary closed embedding over the ground field. -/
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

theorem on_image [Y.Over (Spec (.of K))] (f : Y ⟶ X) [IsClosedImmersion f]
    (w : f ≫ X ↘ Spec (.of K) = Y ↘ Spec (.of K)) (q : Value K (O Y) d a) :
    Value K f.ker.pushforwardSubscheme d a := by
  apply (on_subscheme _).mpr
  have := IsClosedImmersion.isIso_lift f.ker.subschemeι f f.ker.ker_subschemeι
  refine q.move (IsClosedImmersion.lift _ _ f.ker.ker_subschemeι.le) ?_
  change _ ≫ f.ker.subschemeι ≫ X ↘ Spec (.of K) = _
  rw [← Category.assoc, IsClosedImmersion.lift_fac, w]

theorem line_value (f : Line K ⟶ X) [IsClosedImmersion f]
    (h : f ≫ X ↘ Spec (.of K) = ProjCoordinates.ground K 1) :
    Value K f.ker.pushforwardSubscheme 1 1 := by
  let : (Line K).Over (Spec (.of K)) := ⟨ProjCoordinates.ground K 1⟩
  refine on_image f h ((reference K).move (standard K).inv ?_)
  change _ ≫ ProjCoordinates.ground K 1 = _
  rw [← standard_ground, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end
end EPI.Incidence.Coble.CurveEuler
