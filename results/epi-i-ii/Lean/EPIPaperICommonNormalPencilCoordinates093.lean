import EPIPaperICommonLiftKept
import EPIMarkedNormalRank
import EPI.NormalArcLine
import EPI.NormalTangent

/-! Paper I, Section 2. Uniqueness of velocity coordinates and realization by the actual first-order conormal sequence. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open TangentBase Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix EPI.PolynomialJet
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

section
/-! The full conormal family supplies the three-dimensional obstruction space. -/
variable {R : Type u} [CommRing R] {F : TangentBase.Family v R}
  {A : Reduction F.b F.σ v} (P : ∀ w, TangentBase.Slice F A w)
  {f : EPIOneMarkedRees.R K} (C : Realized K (strict v J))

/-- The velocity coordinates are forced by the whole geometric family.
Only one implication on first-order lifts is needed. -/
theorem actual_coordinates (mem : f ∈ sections v J)
    (onto : Function.Surjective (Normal.normal v f)) :
    let _ := overClosed K C.ideal
    ∃ L : LiftedLine (fun w => (P w).model.direction) (strict v J),
      (∀ w, L.N w = markedLine (separate_motion F.distinct w) J) ∧
      ∃! g : C.group ≃ₗ[K] Coker v J,
        ∀ w, g (familyClass _ L C w) = Normal.normal v f w := by
  let _ := overClosed K C.ideal
  have := A.closed F.onto
  have : ∀ w, IsClosedImmersion (P w).model.direction.j := fun w => (P w).model.isClosed
  obtain ⟨L,h,m⟩ := TwoWeights.Lift.with_lines P J
  refine ⟨L,h,unique_coordinates (fun l : Form K => l) (A.generated F.onto F.ker)
    (fun w => (P w).model.direction) (fun w => (P w).evaluates) L C
    (Normal.normal v f) onto (fun w t => ?_) (normal_coker F.distinct J C)⟩
  exact Normal.lift_iff.mp ((m C w).mp t f mem)
end

section
/-! Reconstruct the actual first-order conormal row with both maps fixed. -/
variable {R : Type u} [CommRing R] {F : TangentBase.Family v R}
  {A : Reduction F.b F.σ v} (P : ∀ w, TangentBase.Slice F A w)
  {f : EPIOneMarkedRees.R K} (C : Realized K (strict v J))
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits

def AtVelocity {Z X : Scheme.{u}} [Z.Over (Spec (.of K))] {M : Z.Modules}
    {j : Z ⟶ X} (B : Realized K M) (t : Motion K → Direction j)
    (v : Ten → K × K) (f : EPIOneMarkedRees.R K) (S : B.rows → Prop) : Prop :=
  ∃ w : Motion K, ¬ sexticLift v f w ∧
    (∀ {k : Type u} [Field k] {σ : PowerSeries K →+* k} (inj : Function.Injective σ),
      ArcMotion (seriesArc inj) v (linearArc σ v w) w) ∧
    ∃ (a : unitLine B.ideal.subscheme ⟶ B.inFamily (t w).j)
      (b : B.inFamily (t w).j ⟶ conormal B.ideal) (z : a ≫ b = 0)
      (h : (ShortComplex.mk a b z).ShortExact), S ⟨_,a,b,z,h⟩

/-- An actual motion and a row whose middle object is the conormal
module of the strict sextic in that first-order blow-up. -/
theorem actual_prescribe (mem : f ∈ sections v J)
    (onto : Function.Surjective (Normal.normal v f)) (D : C.rows)
    (ns : ¬ ∃ r : conormal C.ideal ⟶ D.E, r ≫ D.p = 𝟙 _) (S : C.rows → Prop)
    (act : ∀ R : C.rows, R.Same D → S R) :
    AtVelocity C (fun w => (P w).model.direction) v f S := by
  let _ := overClosed K C.ideal
  have := CentreCohomology.integral (separate F.distinct)
  have : ∀ w, IsClosedImmersion (P w).model.direction.j := fun w => (P w).model.isClosed
  obtain ⟨L,_,g,hg,-⟩ := actual_coordinates P C mem onto
  obtain ⟨w,hw⟩ := onto (g (C.cls D))
  refine ⟨w,fun r => ns ((classify_conormal C.cartier).2.2 D |>.mp ?_),
    fun {_} _ {_} inj => line_motion inj v w,?_⟩
  · exact g.injective (hw.symm.trans ((sextic_iff.mp r).trans (map_zero g).symm))
  · obtain ⟨i,p,z,h,k,_,_⟩ := family_row (fun w => (P w).model.direction) L C w
    refine ⟨i,p,z,h,act _ (((classify_conormal C.cartier).2.1 _ D).mpr ?_)⟩
    exact k.symm.trans (g.injective ((hg w).trans hw))
end

end
end EPI.Incidence.Coble.NormalPencil
