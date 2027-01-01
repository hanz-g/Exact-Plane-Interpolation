import EPIPaperICobleSecondNativeExceptionalFibre

/-! The two literal reduced overlap arrows have equal composites into the
one fixed schematic exceptional fibre of this actual affine Rees Proj. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

theorem nativeExceptionalFibre_overlap_comm :
    (Spec.map (CommRingCat.ofHom (nativeExceptionalOverlapLeft I t s))) ≫
      nativeExceptionalFibreChart I t =
    (Spec.map (CommRingCat.ofHom (nativeExceptionalOverlapRight I t s))) ≫
      nativeExceptionalFibreChart I s := by
  let p := nativeExceptionalFibreToProj I
  let c := nativeExceptionalCentreArrow I
  let _ : IsClosedImmersion c := by
    change IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    exact IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of A) I
  let _ : Mono p := (IsPullback.of_hasPullback (reesProjToBaseSpec I) c).mono_fst_of_mono
  apply (cancel_mono p).mp
  let l := Spec.map (CommRingCat.ofHom (nativeExceptionalOverlapLeft I t s))
  let r := Spec.map (CommRingCat.ofHom (nativeExceptionalOverlapRight I t s))
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s)))
  let d := ambientNativeOverlapArrow I t s
  let lA := Spec.map (CommRingCat.ofHom (reesOverlapLeftRing I t s))
  let rA := Spec.map (CommRingCat.ofHom (cobleSecondNativeOverlapRight I t s))
  let qt := Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient I t))
  let qs := Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient I s))
  let jt := ambientNativeChartArrow I t
  let js := ambientNativeChartArrow I s
  change (l ≫ nativeExceptionalFibreChart I t) ≫ p = (r ≫ nativeExceptionalFibreChart I s) ≫ p
  have hl : (l ≫ nativeExceptionalFibreChart I t) ≫ p = q ≫ d := by
    calc
      _ = l ≫ (nativeExceptionalFibreChart I t ≫ p) := Category.assoc _ _ _
      _ = l ≫ (qt ≫ jt) :=
        congrArg (fun k => l ≫ k) (nativeExceptionalFibreChart_proj I t)
      _ = (l ≫ qt) ≫ jt := (Category.assoc _ _ _).symm
      _ = (q ≫ lA) ≫ jt :=
        congrArg (fun k => k ≫ jt) (exceptionalNativeOverlap_left_cartesian I t s).w.symm
      _ = q ≫ (lA ≫ jt) := Category.assoc _ _ _
      _ = q ≫ d := congrArg (fun k => q ≫ k) (ambientNativeOverlap_left I t s)
  have hr : (r ≫ nativeExceptionalFibreChart I s) ≫ p = q ≫ d := by
    calc
      _ = r ≫ (nativeExceptionalFibreChart I s ≫ p) := Category.assoc _ _ _
      _ = r ≫ (qs ≫ js) :=
        congrArg (fun k => r ≫ k) (nativeExceptionalFibreChart_proj I s)
      _ = (r ≫ qs) ≫ js := (Category.assoc _ _ _).symm
      _ = (q ≫ rA) ≫ js :=
        congrArg (fun k => k ≫ js) (exceptionalNativeOverlap_right_cartesian I t s).w.symm
      _ = q ≫ (rA ≫ js) := Category.assoc _ _ _
      _ = q ≫ d := congrArg (fun k => q ≫ k) (ambientNativeOverlap_right I t s)
  exact hl.trans hr.symm

end EPIPaperI.CobleSecondBlowupChart
