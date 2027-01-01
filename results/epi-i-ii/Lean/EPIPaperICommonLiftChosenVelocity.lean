import EPIPaperICommonLiftReadTransition
import EPIPaperICommonLiftOnLines

/-! On every simultaneous slice the moving line and the marked comparison give a single row with the prescribed velocity. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
open TangentBase
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

variable {R : Type u} [CommRing R]
variable {F : TangentBase.Family v R} {A : Reduction F.b F.σ v} (P : ∀ w, TangentBase.Slice F A w)

open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
attribute [local instance] Hartogs.over


open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)




theorem realize_velocity {a : Div} (C : Realized K (strict v a)) (w : Motion K)
    (L : LiftedLine (fun w => (P w).model.direction) (strict v a))
    (h : L.N w = markedLine (separate_motion F.distinct w) a)
    (d : strict v a ≅ (pullback (P w).model.j).obj (strict (movingSites v w) a)) :
    ∃ (e : strict v a ≅ (pullback (P w).model.j).obj (strict (movingSites v w) a))
      (S : Presentation C (P w).model.j (P w).model.T
        (markedLine (separate_motion F.distinct w) a) e (P w).model.hp d),
      C.cls S.row = familyClass (fun w => (P w).model.direction) L C w := by
  obtain ⟨e,k⟩ := at_velocity (a:=a) P C w L h
  have := CentreCohomology.integral (separate F.distinct)
  have : IsClosedImmersion (P w).model.j := (P w).model.closed
  let N := markedLine (separate_motion F.distinct w) a
  obtain ⟨S⟩ := present C (P w).model.j (P w).model.T N e (P w).model.hp d
    (common_unit w (P w).model.j (P w).centralPlane C N d e)
  exact ⟨e,S,S.class_eq.trans k⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
