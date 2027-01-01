import EPIPaperISexticOriginalCobleOldMarkedSeparatedRatioPolynomial
import EPICobleOldSeparatorExactRatioTransport

/-! The polynomial direction in each genuine original ten-centre
separator chart, modulo its original old radius. The quotient
comparison keeps the actual two old multi-centre Rees indices. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIOneMarkedRees BiranII EPI.CobleReesSeparatorCut EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev p (i : Fin 10) := originalCobleAffineOrderedMark K i
private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev J (i : Fin 10) := markedIdeal (p K i)

theorem original_actual_ten_centre_old_separator_radius_quotient_polynomial
    (i : Fin 10) (j : Fin 2) (s : Poly₂ K) (t : Fin 2 → actualReesIndex (I K))
    (hs : s ≠ 0) (ht : ∀ k, (t k).val = s * markedGenerator (p K i) k)
    (hI : (I K).map (algebraMap (Poly₂ K) (Localization.Away s)) =
      (J K i).map (algebraMap (Poly₂ K) (Localization.Away s)))
    (hKeep : IsCoprime (J K i) (Ideal.span (Set.singleton s))) :
    let C := Cut (I K) (t j) s
    let c := coefficient (I K) (t j) s
    let U := Ideal.span (Set.singleton (c (t j).val))
    ∃ E : (C ⧸ U) ≃+* Polynomial K,
      (∀ r : Poly₂ K, E (Ideal.Quotient.mk U (c r)) =
        Polynomial.C (MvPolynomial.eval (markCoordinate (p K i)) r)) ∧
      E (Ideal.Quotient.mk U (includeChart (I K) (t j) s
        (reesChartRatio (I K) (t j) (t (originalOldOtherNativeIndex j))))) = Polynomial.X := by
  let a := t j
  let a' := t (originalOldOtherNativeIndex j)
  let b := originalOldMarkedNativeIndex K i j
  let b' := originalOldMarkedNativeIndex K i (originalOldOtherNativeIndex j)
  let C := Cut (I K) a s
  let D := Cut (J K i) b s
  let c := coefficient (I K) a s
  let g := coefficient (J K i) b s
  let U : Ideal C := Ideal.span (Set.singleton (c a.val))
  let B := actualReesChart (J K i) b
  let β : Poly₂ K →+* B := algebraMap (Poly₂ K) B
  let l := includeChart (J K i) b s
  let V : Ideal D := (nativeExceptionalIdeal (J K i) b).map l
  have H : Comparison (I K) (J K i) a b s := ⟨hs,ht j,hI⟩
  let f := compareEquiv H
  have hV : V = Ideal.span (Set.singleton (g b.val)) := by
    change Ideal.map l (Ideal.span (Set.singleton (β b.val))) =
      Ideal.span (Set.singleton (l (β b.val)))
    exact (Ideal.map_span l (Set.singleton (β b.val))).trans
      (congrArg Ideal.span (Set.image_singleton (f := ⇑l) (a := β b.val)))
  have hU : V = U.map f.toRingHom := hV.trans (original_separator_compare_same_radius_ideal H).symm
  let e := Ideal.quotientEquiv U V f hU
  obtain ⟨G,hC,hR⟩ := original_old_marked_separator_chart_quotient_polynomial K i j s hKeep
  refine ⟨e.trans G,fun r => ?_,?_⟩
  · have he : e (Ideal.Quotient.mk U (c r)) = Ideal.Quotient.mk V (g r) :=
      (Ideal.quotientEquiv_mk U V f hU (c r)).trans
        (congrArg (Ideal.Quotient.mk V) (compareEquiv_coeff H r))
    exact (congrArg G he).trans (hC r)
  · let u := includeChart (I K) a s (reesChartRatio (I K) a a')
    let v := l (reesChartRatio (J K i) b b')
    have hv : f u = v := original_separator_compare_literal_ratio H a' b' (ht (originalOldOtherNativeIndex j))
    have he : e (Ideal.Quotient.mk U u) = Ideal.Quotient.mk V v :=
      (Ideal.quotientEquiv_mk U V f hU u).trans (congrArg (Ideal.Quotient.mk V) hv)
    exact (congrArg G he).trans hR

end EPIPaperISexticProj.E0AlgebraicSpecialization
