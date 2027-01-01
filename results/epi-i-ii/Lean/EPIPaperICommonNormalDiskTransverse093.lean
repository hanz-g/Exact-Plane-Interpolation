import EPIPaperICommonNormalDiskExtend093
import EPIPaperICommonNormalPencilCoordinates093

/-! Paper I, Section 2. Realize any nonsplit conormal class over a transverse disk of marked blow-ups. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open TangentBase Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open Scheme.IdealSheafData
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix EPI.PolynomialJet
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

section
/-! An actual transverse direction hitting the specified extension before any change of middle term. -/
variable {R : Type u} [CommRing R] {F : TangentBase.Family v R}
  {A : Reduction F.b F.σ v} (P : ∀ w, TangentBase.Slice F A w)
  {f : EPIOneMarkedRees.R K} (C : Realized K (strict v J))
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits

theorem choose_motion (mem : f ∈ sections v J) (onto : Function.Surjective (Normal.normal v f))
    (D₀ : C.rows) (ns : ¬ ∃ r : conormal C.ideal ⟶ D₀.E, r ≫ D₀.p = 𝟙 _) :
    ∃ (L : LiftedLine (fun w => (P w).model.direction) (strict v J)) (w : Motion K),
      ¬ sexticLift v f w ∧ familyClass _ L C w = C.cls D₀ := by
  let _ := overClosed K C.ideal
  obtain ⟨L,_,g,hg,-⟩ := actual_coordinates P C mem onto
  obtain ⟨w,hw⟩ := onto (g (C.cls D₀))
  exact ⟨L,w,fun r => ns (((classify_conormal C.cartier).2.2 D₀).mp
    (g.injective (hw.symm.trans ((sextic_iff.mp r).trans (map_zero g).symm)))),
    g.injective ((hg w).trans hw)⟩
end

section
/-! Test the realized conormal of a curve in the flat family over the full discrete valuation ring. -/
variable {f : EPIOneMarkedRees.R K}

/-- The scheme-theoretic central fibre in a flat family, keeping the
linear term of the parameter as the conormal arrow. -/
def OnWhole {E B : Scheme.{u}} [E.Over (Spec (.of K))] {L : E.Modules}
    (u₀ : E ⟶ Copies.SpecOf K) (C : Realized K L) (S : C.rows → Prop)
    (p : B ⟶ Copies.SpecOf (PowerSeries K)) (H : (E ⟶ B) → Prop) : Prop :=
  Flat p ∧ ∃ j : E ⟶ B, H j ∧ IsPullback j u₀ p (zeroTime K) ∧
    ∃ _hj : IsClosedImmersion j,
      AtParameter C j (baseScalar p PowerSeries.X) S

/-- The proof works for the whole family with these specific equations,
without any choice of a new generic lifting. -/
def InDisk (v : Ten → K × K) (f : EPIOneMarkedRees.R K)
    (C : Realized K (strict v J)) (S : C.rows → Prop) : Prop :=
  ∃ w : Motion K, ¬ sexticLift v f w ∧
    (∀ {k : Type u} [Field k] {σ : PowerSeries K →+* k} (inj : Function.Injective σ),
      ArcMotion (seriesArc inj) v (linearArc σ v w) w) ∧
    OnWhole (BlowCenter.family (coordinates v)) C S (BlowCenter.family (diskMarks v w))
      (fun j => down (coordinates v) ≫ planeMap (PowerSeries.constantCoeff (R:=K)) =
        j ≫ down (diskMarks v w))
end

section
/-! Produce the actual flat disk with the prescribed conormal class. -/
variable {f : EPIOneMarkedRees.R K} (C : Realized K (strict v J))
  (D₀ : C.rows) (S : C.rows → Prop) (act : ∀ R : C.rows, R.Same D₀ → S R)
  (d : Function.Injective v) (w : Motion K) (hw : ¬ sexticLift v f w)
  (j : Surface (coordinates v) ⟶ Surface (TangentBase.first v w)) [IsClosedImmersion j]
  (q : IsPullback j (BlowCenter.family (coordinates v)) (BlowCenter.family (TangentBase.first v w))
    (ofRing (Transverse.residue K)))
  (plane : down (coordinates v) ≫ planeMap (Transverse.residue K) =
    j ≫ down (TangentBase.first v w))
include act d hw q plane

theorem disk_of_parameter
    (r : AtParameter C j (parameterOn K (BlowCenter.family (TangentBase.first v w)))
      (fun R => R.Same D₀)) :
    InDisk v f C S := by
  obtain ⟨k,a⟩ := straight v w d
  have ck := disk_closed _ _ _ a.sq
  have b : down (coordinates v) ≫ planeMap (PowerSeries.constantCoeff (R:=K)) =
      (j ≫ k) ≫ down (diskMarks v w) := by
    have b₀ : (Transverse.residue K).comp (twoDigits K) = PowerSeries.constantCoeff := rfl
    rw [← b₀,← coefficient_comp,← Category.assoc,plane,Category.assoc,a.plane.w,Category.assoc]
  refine ⟨w,hw,fun {_} _ {_} inj => line_motion inj v w,a.flat,j ≫ k,b,central_square a q,
    inferInstance,?_⟩
  exact whole_row C j k _ _ a.sq _ q.w D₀ r S act
end

section
/-! The full family of actual velocities realizes the specified conormal extension over the whole disk. -/
variable {f : EPIOneMarkedRees.R K} (C : Realized K (strict v J))

/-- Every nonsplit conormal extension is realized on such a disk.
A single simultaneous family supplies all of the velocity classes. -/
theorem choose_disk (d : Function.Injective v) (mem : f ∈ sections v J)
    (onto : Function.Surjective (Normal.normal v f)) (D₀ : C.rows)
    (ns : ¬ ∃ r : conormal C.ideal ⟶ D₀.E, r ≫ D₀.p = 𝟙 _)
    (S : C.rows → Prop) (act : ∀ R : C.rows, R.Same D₀ → S R) :
    InDisk v f C S := by
  let F := TangentBase.simultaneous d
  obtain ⟨A⟩ := reduce_to F.sep F.atCentre
  choose P sq using slice_square F A
  obtain ⟨L,w,hw,q⟩ := choose_motion P C mem onto D₀ ns
  have := CentreCohomology.integral (separate d)
  have := (P w).model.isClosed
  apply disk_of_parameter C D₀ S act d w hw (P w).model.j (sq w) (P w).centralPlane
  let T := (P w).model.direction
  exact jet_row C (P w).model.j T.T (L.N w) (L.onSlice w) T.hp D₀ q
end

end
end EPI.Incidence.Coble.NormalPencil
