import EPIEllipticExtensionOneDimensional

/-! Classify actual nonzero conormal rows, keeping the distinguished inclusion fixed. -/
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


theorem compare_rows (h : Module.finrank K C.group = 1) (R S : C.rows)
    (r : C.cls R ≠ 0) (t : C.cls S ≠ 0) :
    let L := conormalBundle C.cartier
    let F := L.tensorRightDualEquivalence
    let d := LineExtension.trivialization L
    ∃! x : K, x ≠ 0 ∧ ∃! a : conormal C.ideal ≅ conormal C.ideal,
      ExtRow.read (F:=F) d a.hom = x • ExtRow.generator d ∧
      ∃! e : R.E ≅ S.E, R.Oriented S a e := by
  intro L F d
  let T : Cohomology (F.functor.obj (unitLine C.ideal.subscheme)) 1 ≃ₗ[K] C.group :=
    cohomologyBaseLinearEquivOfIso K (LineExtension.unitor L) 1
  have l : Module.finrank K (Cohomology (F.functor.obj (unitLine C.ideal.subscheme)) 1) = 1 :=
    T.finrank_eq.trans h
  have b (U : C.rows) (n : C.cls U ≠ 0) :
      ExtRow.boundary (F:=F) d U ≠ 0 := by
    intro k
    exact n ((classify_conormal C.cartier).2.2 U |>.mpr
      ((ExtRow.boundary_zero_iff (F:=F) d U).mp k))
  exact ExtRow.unique_scale (F:=F) d R S l (b R r) (b S t) (LineExtension.rigid L C.rigid)

end
end EPI.ActualNormalConnecting.Realized
