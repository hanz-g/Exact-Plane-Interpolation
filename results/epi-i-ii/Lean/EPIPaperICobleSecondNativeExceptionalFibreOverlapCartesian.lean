import EPIPaperICobleSecondNativeExceptionalFibreOverlap

/-! The reduced product chart is the schematic intersection of the
two genuine native quotient charts inside the same exceptional fibre. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

/-- Native Spec overlap = the actual intersection of the two ambient
degree-one charts, using both projections of the pinned Proj isomorphism. -/
theorem ambientNativeOverlap_cartesian :
    IsPullback
      (Spec.map (CommRingCat.ofHom (reesOverlapLeftRing I t s)))
      (Spec.map (CommRingCat.ofHom (cobleSecondNativeOverlapRight I t s)))
      (ambientNativeChartArrow I t) (ambientNativeChartArrow I s) := by
  let G := reesAlgebra.grade I
  let x := actualReesMonomial I t * actualReesMonomial I s
  have hx : x = actualReesMonomial I t * actualReesMonomial I s := rfl
  let hT := reesAlgebra.monomialDegreeOne_mem_grade t.property.1
  let hS := reesAlgebra.monomialDegreeOne_mem_grade s.property.1
  let jT := ambientNativeChartArrow I t
  let jS := ambientNativeChartArrow I s
  let l := Spec.map (CommRingCat.ofHom (reesOverlapLeftRing I t s))
  let r := Spec.map (CommRingCat.ofHom (cobleSecondNativeOverlapRight I t s))
  let e : pullback jT jS ≅ Spec (CommRingCat.of (reesOverlap I t s)) :=
    Proj.pullbackAwayιIso G hT Nat.zero_lt_one hS Nat.zero_lt_one hx
  have hl : e.inv ≫ pullback.fst jT jS = l :=
    Proj.pullbackAwayιIso_inv_fst G hT Nat.zero_lt_one hS Nat.zero_lt_one hx
  have hr : e.inv ≫ pullback.snd jT jS = r :=
    Proj.pullbackAwayιIso_inv_snd G hT Nat.zero_lt_one hS Nat.zero_lt_one hx
  exact (IsPullback.of_hasPullback jT jS).of_iso' e.symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (hl.trans (Category.comp_id l).symm)
    (hr.trans (Category.comp_id r).symm)
    ((Category.id_comp jT).trans (Category.comp_id jT).symm)
    ((Category.id_comp jS).trans (Category.comp_id jS).symm)

theorem nativeExceptionalFibreOverlap_cartesian :
    IsPullback
      (Spec.map (CommRingCat.ofHom (nativeExceptionalOverlapRight I t s)))
      (Spec.map (CommRingCat.ofHom (nativeExceptionalOverlapLeft I t s)))
      (nativeExceptionalFibreChart I s) (nativeExceptionalFibreChart I t) := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeExceptionalOverlapIdeal I t s)))
  let l := Spec.map (CommRingCat.ofHom (nativeExceptionalOverlapLeft I t s))
  let r := Spec.map (CommRingCat.ofHom (nativeExceptionalOverlapRight I t s))
  let rA := Spec.map (CommRingCat.ofHom (cobleSecondNativeOverlapRight I t s))
  let qt := Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient I t))
  let qs := Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient I s))
  let jt := ambientNativeChartArrow I t
  let js := ambientNativeChartArrow I s
  let ft := nativeExceptionalFibreChart I t
  let fs := nativeExceptionalFibreChart I s
  let p := nativeExceptionalFibreToProj I
  have h₀ : IsPullback (q ≫ rA) l js (qt ≫ jt) :=
    (exceptionalNativeOverlap_left_cartesian I t s).paste_horiz
      (ambientNativeOverlap_cartesian I t s).flip
  have htop : q ≫ rA = r ≫ qs := (exceptionalNativeOverlap_right_cartesian I t s).w
  have hbot : ft ≫ p = qt ≫ jt := nativeExceptionalFibreChart_proj I t
  have h : IsPullback (r ≫ qs) l js (ft ≫ p) :=
    (congrArg₂ (fun a b => IsPullback a l js b) htop hbot.symm).mp h₀
  exact h.of_right (nativeExceptionalFibre_overlap_comm I t s).symm
    (nativeExceptionalFibreChart_cartesian I s).flip

end EPIPaperI.CobleSecondBlowupChart
