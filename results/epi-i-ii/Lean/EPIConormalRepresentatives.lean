import EPIConormalRigidComparison
import EPIActualNormalSystem

/-! Representatives of obstruction classes on a fixed rigid divisor.
The choice only supplies a sheaf representing a prescribed class.
Comparison with the geometric deformation is a separate question. -/
namespace EPI.ActualNormalConnecting.Realized
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] {M : X.Modules} (C : Realized k M)

abbrev rows := conormalRows C.ideal
abbrev cls (R : C.rows) : C.group := extensionClass C.cartier R

def representative (x : C.group) : C.rows :=
  ((classify_conormal C.cartier).1 x).choose

theorem cls_rep (x : C.group) : C.cls (C.representative x) = x :=
  ((classify_conormal C.cartier).1 x).choose_spec

def Identifies (x : C.group) (R : C.rows) : Prop :=
  ∃! e, (C.representative x).Fixed R e

theorem identifies_iff (x : C.group) (R : C.rows) :
    C.Identifies x R ↔ x = C.cls R :=
  (classify_rigid C.cartier C.rigid _ _).trans
    (congrArg (fun t => t = C.cls R) (C.cls_rep x)).to_iff

theorem split_iff (x : C.group) :
    (∃! r : conormal C.ideal ⟶ (C.representative x).E,
      r ≫ (C.representative x).p = 𝟙 (conormal C.ideal)) ↔ x = 0 :=
  (unique_lift C.cartier C.rigid _).trans
    (congrArg (fun t => t = 0) (C.cls_rep x)).to_iff

end
end EPI.ActualNormalConnecting.Realized
