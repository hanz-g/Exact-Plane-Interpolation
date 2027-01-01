import EPIEllipticExtensionRigidIsomorphism
import EPIEllipticExtensionConormal
import TauCeti.AlgebraicGeometry.Cohomology.ConstantField
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

/-! The one-dimensional obstruction group itself forces the constant field. The oriented isomorphism is unique. -/
namespace EPI.ActualNormalConnecting.Realized
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ExtRow
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {M : X.Modules} (C : Realized K M)
attribute [local instance] overClosed


theorem unique_nonsplit [IsIntegral C.ideal.subscheme]
    [IsProper (C.ideal.subscheme ↘ Spec (.of K))]
    (h : Module.finrank K C.group = 1) (R S : C.rows)
    (r : C.cls R ≠ 0) (t : C.cls S ≠ 0) :
    ∃! e : R.E ≅ S.E, ∃ a : conormal C.ideal ≅ conormal C.ideal, R.Oriented S a e := by
  let L := conormalBundle C.cartier
  let F := L.tensorRightDualEquivalence
  let d := LineExtension.trivialization L
  let T : Cohomology (F.functor.obj (unitLine C.ideal.subscheme)) 1 ≃ₗ[K] C.group :=
    cohomologyBaseLinearEquivOfIso K (LineExtension.unitor L) 1
  have l : Module.finrank K (Cohomology (F.functor.obj (unitLine C.ideal.subscheme)) 1) = 1 :=
    T.finrank_eq.trans h
  have b (U : C.rows) (n : C.cls U ≠ 0) :
      ExtRow.boundary (F:=F) d U ≠ 0 := by
    intro k
    exact n ((classify_conormal C.cartier).2.2 U |>.mpr
      ((ExtRow.boundary_zero_iff (F:=F) d U).mp k))
  have g := Scheme.isField_globalSections_of_isReduced_of_connectedSpace C.ideal.subscheme K
  have w := finrank_cohomology_zero_trivial_dvd_finrank_cohomology K g (normal C.ideal) 1
  let c : Cohomology (unitLine C.ideal.subscheme) 0 ≃ₗ[K]
      Cohomology (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C.ideal.subscheme).obj 0 :=
    (trivialCohomologyBaseLinearEquiv K C.ideal.subscheme 0).symm
  have dim : Module.finrank K (Cohomology (unitLine C.ideal.subscheme) 0) = 1 :=
    c.finrank_eq.trans
      (Nat.eq_one_of_dvd_one (dvd_trans w (dvd_of_eq h)))
  exact ExtRow.one_iso (F:=F) d R S l dim (b R r) (b S t) (LineExtension.rigid L C.rigid)

end
end EPI.ActualNormalConnecting.Realized
