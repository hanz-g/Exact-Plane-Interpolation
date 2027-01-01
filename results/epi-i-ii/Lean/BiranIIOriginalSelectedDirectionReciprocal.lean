import BiranIIOriginalMovingDirectionDistinctNearRoster
import BiranIINativeOriginalMovingDirectionWeightedPrincipalFrame
import EPIPaperICobleSecondNativeExceptionalOverlapGeometry
import BiranIINativeOriginalMovingDirectionPrincipalRoster

/-! The original vertical pivot does not create a new marked family.
On the actual common Rees localization the two genuinely selected
near-direction arrows at reciprocal nonzero slopes are equal, with
the same original separator and same actual field map. -/
namespace BiranII.OriginalSelectedDirectionReciprocal
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open EPIOneMarkedRees EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.CobleSecondBlowupChart
open EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionPrincipalRoster
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem native_eval_unique
    (p : k × k) (i : Fin 2) (s : R k) (t : k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0)
    (F : NativeSelectedCutRing p i s →+* k)
    (hBase : ∀ f : R k, F (nativeSelectedCutBaseCoeff p i s f) =
      MvPolynomial.eval (markCoordinate p) f)
    (hSlope : F (localizedDirectionCoefficient p i (nativeCoeff p i s) (slope p i)) = t) :
    F = localizedDirectionEval p i (nativeCoeff p i s) t
      (actual_direction_base_separator_nonzero p i s hs t) := by
  let Q := localizedDirectionEval p i (nativeCoeff p i s) t
      (actual_direction_base_separator_nonzero p i s hs t)
  let c := localizedDirectionCoefficient p i (nativeCoeff p i s)
  have hQ (f : R k) : Q (nativeSelectedCutBaseCoeff p i s f) =
      MvPolynomial.eval (markCoordinate p) f :=
    (actual_localized_direction_eval_on_coefficient p i (nativeCoeff p i s) t
      (actual_direction_base_separator_nonzero p i s hs t) _).trans
      (actual_direction_eval_on_original_plane_coefficient p i t f)
  have hQ' : Q (c (slope p i)) = t :=
    (actual_localized_direction_eval_on_coefficient p i (nativeCoeff p i s) t
      (actual_direction_base_separator_nonzero p i s hs t) _).trans
      ((actual_original_first_direction_mark k p i t).2.2.2)
  have hPoly : (F.comp c).comp (native p i) = (Q.comp c).comp (native p i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change F (c (native p i (MvPolynomial.C r))) = Q (c (native p i (MvPolynomial.C r)))
      rw [native_C]
      exact (hBase _).trans (hQ _).symm
    · intro j
      fin_cases j
      · change F (c (native p i (MvPolynomial.X 0))) = Q (c (native p i (MvPolynomial.X 0)))
        rw [native_r]
        exact (hBase (markedGenerator p i)).trans (hQ (markedGenerator p i)).symm
      · change F (c (native p i (MvPolynomial.X 1))) = Q (c (native p i (MvPolynomial.X 1)))
        rw [native_t]
        exact hSlope.trans hQ'.symm
  change F = Q
  apply IsLocalization.ringHom_ext (Submonoid.powers (nativeCoeff p i s))
  apply RingHom.ext
  intro z
  obtain ⟨f,rfl⟩ := native_onto p i z
  exact RingHom.congr_fun hPoly f

variable {ι : Type w} [Fintype ι]

theorem actual_original_selected_direction_reciprocal_mark
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → actualReesIndex (center p))
    (e : ∀ i, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p j) i s)
    (hCoe : ∀ i f, e i (coefficient (center p) (a i) s f) = nativeSelectedCutBaseCoeff (p j) i s f)
    (hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (hRatio : ∀ i : Fin 2, e i (includeChart (center p) (a i) s
        (reesChartRatio (center p) (a i) (a i.rev))) =
      localizedDirectionCoefficient (p j) i (nativeCoeff (p j) i s) (slope (p j) i))
    (t : k) (ht : t ≠ 0) :
    originalGlobalSelectedDirectionMark p j 1 s (a 1) (e 1) hKeep t =
      originalGlobalSelectedDirectionMark p j 0 s (a 0) (e 0) hKeep t⁻¹ := by
  let I := center p
  let ρ (i : Fin 2) (u : k) := originalGlobalSelectedDirectionEval p j i s hKeep u
  let q (i : Fin 2) (u : k) : actualReesChart I (a i) →+* k :=
    (ρ i u).comp ((e i).toRingHom.comp (includeChart I (a i) s))
  have hBase (i : Fin 2) (u : k) (f : R k) :
      q i u (algebraMap (R k) (actualReesChart I (a i)) f) = MvPolynomial.eval (markCoordinate (p j)) f := by
    change ρ i u (e i (coefficient I (a i) s f)) = _
    rw [hCoe]
    exact (actual_localized_direction_eval_on_coefficient (p j) i (nativeCoeff (p j) i s) u
      (actual_direction_base_separator_nonzero (p j) i s hKeep u) _).trans
      (actual_direction_eval_on_original_plane_coefficient (p j) i u f)
  have hRev1 : (1 : Fin 2).rev = 0 := by decide
  have hRev0 : (0 : Fin 2).rev = 1 := by decide
  have hR1 := hRatio 1
  rw [hRev1] at hR1
  have hR0 := hRatio 0
  rw [hRev0] at hR0
  have ht1 : q 1 t (reesChartRatio I (a 1) (a 0)) = t :=
    (congrArg (ρ 1 t) hR1).trans (actual_original_global_selected_direction_eval_slope p j 1 s hKeep t)
  let l := reesOverlapLeftRing I (a 1) (a 0)
  let r := cobleSecondNativeOverlapRight I (a 1) (a 0)
  let _ : Algebra (actualReesChart I (a 1)) (reesOverlap I (a 1) (a 0)) := l.toAlgebra
  let _ : IsLocalization.Away (reesChartRatio I (a 1) (a 0)) (reesOverlap I (a 1) (a 0)) :=
    reesOverlap_isLocalization I (a 1) (a 0)
  have hU : IsUnit (q 1 t (reesChartRatio I (a 1) (a 0))) :=
    isUnit_iff_ne_zero.mpr (fun h => ht (ht1.symm.trans h))
  let Q : reesOverlap I (a 1) (a 0) →+* k :=
    IsLocalization.Away.lift (S := reesOverlap I (a 1) (a 0)) (g := q 1 t) _ hU
  have hL (z : actualReesChart I (a 1)) : Q (l z) = q 1 t z :=
    IsLocalization.Away.lift_eq (S := reesOverlap I (a 1) (a 0)) (g := q 1 t)
      (reesChartRatio I (a 1) (a 0)) hU z
  let qR := Q.comp r
  have hSame (f : R k) :
      r (algebraMap (R k) (actualReesChart I (a 0)) f) =
        l (algebraMap (R k) (actualReesChart I (a 1)) f) :=
    (cobleSecondNativeOverlap_right_coeff I (a 1) (a 0) f).trans
      (HomogeneousLocalization.awayMap_algebraMap (R := R k)
        (reesAlgebra.monomialDegreeOne_mem_grade (a 0).property.1)
        (rfl : actualReesMonomial I (a 1) * actualReesMonomial I (a 0) = _) f).symm
  have hBaseR (f : R k) :
      qR (algebraMap (R k) (actualReesChart I (a 0)) f) = MvPolynomial.eval (markCoordinate (p j)) f :=
    (congrArg Q (hSame f)).trans ((hL _).trans (hBase 1 t f))
  have hProd : t * qR (reesChartRatio I (a 0) (a 1)) = 1 := by
    have he := (map_mul Q _ _).symm.trans
      ((congrArg Q (cobleSecondNativeOverlap_ratios_mul I (a 1) (a 0))).trans (map_one Q))
    change Q (l (reesChartRatio I (a 1) (a 0))) * qR (reesChartRatio I (a 0) (a 1)) = 1 at he
    rw [hL,ht1] at he
    exact he
  have hSlopeR : qR (reesChartRatio I (a 0) (a 1)) = t⁻¹ :=
    mul_left_cancel₀ ht (hProd.trans (mul_inv_cancel₀ ht).symm)
  have hSep : IsUnit (qR (algebraMap (R k) (actualReesChart I (a 0)) s)) := by
    rw [hBaseR]
    exact isUnit_iff_ne_zero.mpr hKeep
  let ω : Cut I (a 0) s →+* k :=
    IsLocalization.Away.lift (S := Cut I (a 0) s) (g := qR) _ hSep
  have hω (z : actualReesChart I (a 0)) : ω (includeChart I (a 0) s z) = qR z :=
    IsLocalization.Away.lift_eq (S := Cut I (a 0) s) (g := qR)
      (algebraMap (R k) (actualReesChart I (a 0)) s) hSep z
  let F := ω.comp (e 0).symm.toRingHom
  have hFB (f : R k) : F (nativeSelectedCutBaseCoeff (p j) 0 s f) =
      MvPolynomial.eval (markCoordinate (p j)) f := by
    change ω ((e 0).symm (nativeSelectedCutBaseCoeff (p j) 0 s f)) = _
    rw [← hCoe 0 f,RingEquiv.symm_apply_apply]
    exact (hω _).trans (hBaseR f)
  have hFS : F (localizedDirectionCoefficient (p j) 0 (nativeCoeff (p j) 0 s) (slope (p j) 0)) = t⁻¹ := by
    change ω ((e 0).symm (localizedDirectionCoefficient (p j) 0 (nativeCoeff (p j) 0 s) (slope (p j) 0))) = _
    rw [← hR0,RingEquiv.symm_apply_apply,hω]
    exact hSlopeR
  have hF : F = ρ 0 t⁻¹ := native_eval_unique (p j) 0 s t⁻¹ hKeep F hFB hFS
  have hQR : qR = q 0 t⁻¹ := by
    apply RingHom.ext
    intro z
    have hh := RingHom.congr_fun hF ((e 0) (includeChart I (a 0) s z))
    change ω ((e 0).symm ((e 0) (includeChart I (a 0) s z))) = q 0 t⁻¹ z at hh
    rw [RingEquiv.symm_apply_apply,hω] at hh
    exact hh
  have hQL : Q.comp l = q 1 t := RingHom.ext hL
  let B := originalFiniteProjectiveFirstAffineArrow p
  let v (i : Fin 2) : Spec (CommRingCat.of (actualReesChart I (a i))) ⟶ Proj (reesAlgebra.grade I) :=
    ambientNativeChartArrow I (a i)
  let W : Spec (CommRingCat.of (reesOverlap I (a 1) (a 0))) ⟶ Proj (reesAlgebra.grade I) :=
    ambientNativeOverlapArrow I (a 1) (a 0)
  have hMark (i : Fin 2) (u : k) :
      originalGlobalSelectedDirectionMark p j i s (a i) (e i) hKeep u =
        Spec.map (CommRingCat.ofHom (q i u)) ≫ v i ≫ B := by
    change Spec.map (CommRingCat.ofHom (ρ i u)) ≫ Spec.map (CommRingCat.ofHom (e i).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (includeChart I (a i) s)) ≫ v i ≫ B = _
    let x := Spec.map (CommRingCat.ofHom (ρ i u))
    let y := Spec.map (CommRingCat.ofHom (e i).toRingHom)
    let z := Spec.map (CommRingCat.ofHom (includeChart I (a i) s))
    change x ≫ y ≫ z ≫ v i ≫ B = _
    have hMap : x ≫ y ≫ z = Spec.map (CommRingCat.ofHom (q i u)) := by
      dsimp only [x,y,z]
      rw [← Spec.map_comp,← CommRingCat.ofHom_comp,← Spec.map_comp,← CommRingCat.ofHom_comp]
    have hA : (x ≫ y ≫ z) ≫ v i ≫ B = x ≫ y ≫ z ≫ v i ≫ B :=
      (Category.assoc x (y ≫ z) (v i ≫ B)).trans
        (congrArg (fun g => x ≫ g) (Category.assoc y z (v i ≫ B)))
    exact hA.symm.trans (congrArg (fun g => g ≫ v i ≫ B) hMap)
  let g : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (reesOverlap I (a 1) (a 0))) :=
    Spec.map (CommRingCat.ofHom Q)
  let gL : Spec (CommRingCat.of (reesOverlap I (a 1) (a 0))) ⟶
      Spec (CommRingCat.of (actualReesChart I (a 1))) := Spec.map (CommRingCat.ofHom l)
  let gR : Spec (CommRingCat.of (reesOverlap I (a 1) (a 0))) ⟶
      Spec (CommRingCat.of (actualReesChart I (a 0))) := Spec.map (CommRingCat.ofHom r)
  have hLC : gL ≫ v 1 = W := ambientNativeOverlap_left I (a 1) (a 0)
  have hRC : gR ≫ v 0 = W := ambientNativeOverlap_right I (a 1) (a 0)
  have hGL : Spec.map (CommRingCat.ofHom (q 1 t)) = g ≫ gL := by
    change Spec.map (CommRingCat.ofHom (q 1 t)) =
      Spec.map (CommRingCat.ofHom Q) ≫ Spec.map (CommRingCat.ofHom l)
    rw [← hQL,CommRingCat.ofHom_comp,Spec.map_comp]
  have hGR : Spec.map (CommRingCat.ofHom (q 0 t⁻¹)) = g ≫ gR := by
    change Spec.map (CommRingCat.ofHom (q 0 t⁻¹)) =
      Spec.map (CommRingCat.ofHom Q) ≫ Spec.map (CommRingCat.ofHom r)
    rw [← hQR,show qR = Q.comp r from rfl,CommRingCat.ofHom_comp,Spec.map_comp]
  have hLeft : Spec.map (CommRingCat.ofHom (q 1 t)) ≫ v 1 = g ≫ W :=
    (congrArg (fun f => f ≫ v 1) hGL).trans
      ((Category.assoc g gL (v 1)).trans (congrArg (fun f => g ≫ f) hLC))
  have hRight : Spec.map (CommRingCat.ofHom (q 0 t⁻¹)) ≫ v 0 = g ≫ W :=
    (congrArg (fun f => f ≫ v 0) hGR).trans
      ((Category.assoc g gR (v 0)).trans (congrArg (fun f => g ≫ f) hRC))
  refine (hMark 1 t).trans (?_ : Spec.map (CommRingCat.ofHom (q 1 t)) ≫ v 1 ≫ B = _)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun f => f ≫ B) (hLeft.trans hRight.symm)).trans ?_
  exact (Category.assoc _ _ _).trans (hMark 0 t⁻¹).symm

end
end BiranII.OriginalSelectedDirectionReciprocal
