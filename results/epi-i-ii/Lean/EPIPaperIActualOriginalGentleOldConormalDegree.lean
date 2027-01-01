import EPIPaperIActualGentleStrictConormalOldClass
import EPINativeActualOldExceptionalConormalDegree
import EPIPaperIProperUnion

/-! The actual slow conormal bundle restricts to degree one on the
literal old gentle component of the SAME original second deformation.
The ambient Cartier class cancellation is used before any scalar frame
choice. This is the native degree-(1,0) origin-line component, not the
corrected arbitrary signed line. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (Old gentleStrict)
open EPI.Incidence.Coble.SpecialUnion (gentlePiece oldIdeal)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}

abbrev actualOriginalGentleConormalBundle (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    InvertibleSheaf (gentleStrict V t).subscheme :=
  (InvertibleSheaf.pullback (gentleStrict V t).subschemeι).obj
    (actual_gentle_strict_cartier a h).toInvertibleSheaf

def actualOriginalGentleOldComponent (o : Old a h) :
    ProjCoordinates.space K 1 ⟶ (gentleStrict V t).subscheme :=
  IsClosedImmersion.lift (gentleStrict V t).subschemeι (gentlePiece a h)
    ((gentleStrict V t).ker_subschemeι.le.trans
      (le_sup_left.trans (SpecialUnion.gentle_old o).le))

theorem actual_original_gentle_old_component_fac (o : Old a h) :
    actualOriginalGentleOldComponent o ≫ (gentleStrict V t).subschemeι = gentlePiece a h :=
  IsClosedImmersion.lift_fac _ _ _

theorem actual_original_gentle_old_conormal_degree (o : Old a h) :
    let _ : (ProjCoordinates.space K 1).Over (Spec (.of K)) := ⟨ProjCoordinates.ground K 1⟩
    ((InvertibleSheaf.pullback (actualOriginalGentleOldComponent o)).obj
      (actualOriginalGentleConormalBundle a h)).eulerDegree K = 1 := by
  intro overP
  let P := ProjCoordinates.space K 1
  let : P.Over (Spec (.of K)) := overP
  let q := (gentleStrict V t).subschemeι
  let j := actualOriginalGentleOldComponent o
  let B := (actual_gentle_strict_cartier a h).toInvertibleSheaf
  let M := actualOriginalGentleConormalBundle a h
  let c := MarkLine.directionMap h.apart (chooseAll h.apart) 0
  let l := alphaActualSecondOldLift a h
  let N := (ExceptionalWeight.one_component h.apart 0).isEffectiveCartier.toInvertibleSheaf
  have hj : j ≫ q = c ≫ l := actual_original_gentle_old_component_fac o
  have hClass : mk ((InvertibleSheaf.pullback j).obj M) =
      mk ((InvertibleSheaf.pullback c).obj N) := by
    calc
      _ = LineBundleClass.pullback j (mk M) := (LineBundleClass.pullback_mk j M).symm
      _ = LineBundleClass.pullback j (LineBundleClass.pullback q (mk B)) :=
        congrArg (LineBundleClass.pullback j) (LineBundleClass.pullback_mk q B).symm
      _ = LineBundleClass.pullback (j ≫ q) (mk B) :=
        LineBundleClass.pullback_comp j q _
      _ = LineBundleClass.pullback (c ≫ l) (mk B) :=
        congrArg (fun k => LineBundleClass.pullback k (mk B)) hj
      _ = LineBundleClass.pullback c (LineBundleClass.pullback l (mk B)) :=
        (LineBundleClass.pullback_comp c l _).symm
      _ = LineBundleClass.pullback c (mk N) :=
        congrArg (LineBundleClass.pullback c) (actual_gentle_strict_old_ideal_class a h)
      _ = _ := LineBundleClass.pullback_mk c N
  have hd := congrArg (LineBundleClass.eulerDegree K) hClass
  rw [LineBundleClass.eulerDegree_mk,LineBundleClass.eulerDegree_mk] at hd
  exact hd.trans (actual_original_old_exceptional_direction_degree h.apart 0)

end
end EPI.Incidence.Coble.ActualSecondGeometry
