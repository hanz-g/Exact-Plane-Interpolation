import EPIPaperISexticOriginalCobleCubicOldPlaneFrameRead
import EPIPaperISexticOriginalCobleOldActualTenCentreSeparatorFibrePolynomial

/-! On a genuine original selected ten-centre Rees cut, the cubic's
coefficient modulo the original radius is the scalar at the same
originally labelled node. In particular the cubic is divisible by
that native exceptional radius at the other nine marks. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj BiranII EPIOneMarkedRees EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark (pointEval)
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev m (i : Fin 10) := originalCobleAffineOrderedMark K i
private abbrev J (i : Fin 10) := markedIdeal (m K i)

private theorem oldTupleEval_same_original (i : Fin 10) :
    MvPolynomial.eval (markCoordinate (m K i)) =
      (pointEval (originalCobleOldRosterA K i) (originalCobleOldRosterB K i)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact (MvPolynomial.eval_C c).trans (MvPolynomial.aeval_C _ c).symm
  · intro j
    have h₀ : MvPolynomial.eval (markCoordinate (m K i)) (MvPolynomial.X j) =
        markCoordinate (m K i) j := MvPolynomial.eval_X (f := markCoordinate (m K i)) j
    have h₁ : (pointEval (originalCobleOldRosterA K i) (originalCobleOldRosterB K i)).toRingHom
        (MvPolynomial.X j) = (if j=0 then originalCobleOldRosterA K i else originalCobleOldRosterB K i) :=
      MvPolynomial.aeval_X _ _
    exact h₀.trans ((show markCoordinate (m K i) j =
      (if j=0 then originalCobleOldRosterA K i else originalCobleOldRosterB K i) by
        fin_cases j <;> rfl).trans h₁.symm)

theorem originalCobleCubicReadModuloSameExceptionalRadius
    (p : planeGrade K 3) (i : Fin 10) (j : Fin 2) (s : Poly₂ K)
    (t : Fin 2 → actualReesIndex (I K)) (hs : s ≠ 0)
    (ht : ∀ k, (t k).val = s * markedGenerator (m K i) k)
    (hI : (I K).map (algebraMap (Poly₂ K) (Localization.Away s)) =
      (J K i).map (algebraMap (Poly₂ K) (Localization.Away s)))
    (hKeep : IsCoprime (J K i) (Ideal.span (Set.singleton s))) :
    let C := Cut (I K) (t j) s
    let c := coefficient (I K) (t j) s
    let r := c (t j).val
    let U := Ideal.span (Set.singleton r)
    let p₀ := c (originalCobleCubicOnOldAffinePlane K p)
    ∃ E : (C ⧸ U) ≃+* Polynomial K,
      E (Ideal.Quotient.mk U p₀) = Polynomial.C (originalCobleCubicAtNode K (originalCobleFinTenOrder i) p.val) ∧
      ((r ∣ p₀) ↔ originalCobleCubicAtNode K (originalCobleFinTenOrder i) p.val = 0) := by
  let C := Cut (I K) (t j) s
  let c := coefficient (I K) (t j) s
  let r := c (t j).val
  let U := Ideal.span (Set.singleton r)
  let p₀ := originalCobleCubicOnOldAffinePlane K p
  let v := originalCobleCubicAtNode K (originalCobleFinTenOrder i) p.val
  obtain ⟨E,hE,_⟩ := original_actual_ten_centre_old_separator_radius_quotient_polynomial K i j s t hs ht hI hKeep
  have hEval₀ : MvPolynomial.eval (markCoordinate (m K i)) p₀ =
      (pointEval (originalCobleOldRosterA K i) (originalCobleOldRosterB K i)) p₀ :=
    RingHom.congr_fun (oldTupleEval_same_original K i) p₀
  have hEval : MvPolynomial.eval (markCoordinate (m K i)) p₀ = v :=
    hEval₀.trans (originalCobleCubicOldPlaneEvaluationAtSameMark K p (originalCobleFinTenOrder i))
  have he : E (Ideal.Quotient.mk U (c p₀)) = Polynomial.C v :=
    (hE p₀).trans (congrArg Polynomial.C hEval)
  refine ⟨E,he,?_⟩
  constructor
  · intro h
    have hq : Ideal.Quotient.mk U (c p₀) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
    exact Polynomial.C_injective (he.symm.trans ((congrArg E hq).trans
      ((map_zero E).trans ((map_zero (Polynomial.C : K →+* Polynomial K)).symm))))
  · intro h
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply E.injective
    exact he.trans ((congrArg Polynomial.C h).trans
      ((map_zero (Polynomial.C : K →+* Polynomial K)).trans (map_zero E).symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
