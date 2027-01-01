import BiranIIOriginalMovingDirectionFiniteMarkedChart
import BiranIIOriginalMovingDirectionProjectivePlaneFirstChart
import BiranIINativeOriginalMovingDirectionPrincipalRoster
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import EPIPaperIOriginalX0MarkedPointNativeReadback
import EPIPaperIActualOriginalTenCenterProjectiveSupportCover

/-! Compose the exact one-mark principal chart comparison
with the original proper-center Rees Proj and official global blowup.
The moving point is then an actual morphism on that same global B. -/
namespace BiranII.OriginalMovingDirectionGlobalSelectedPivot
open AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees BiranII EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Incidence.Coble.PlaneBlowup
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OriginalX0MarkedPointNativeReadback
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionPrincipalRoster
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionFiniteMarkedChart
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev N (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k) :=
  Localization.Away (nativeCoeff (p j) i s)
private abbrev cN (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k) :
    R k →+* N p j i s :=
  (localizedDirectionCoefficient (p j) i (nativeCoeff (p j) i s)).comp (nativeCoeff (p j) i)

def originalGlobalSelectedDirectionPivot
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k)
    (a : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* N p j i s) :
    Spec (CommRingCat.of (N p j i s)) ⟶ (originalFiniteProjectiveCenter p).blowup :=
  Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (includeChart (center p) a s)) ≫
    Proj.awayι (ReesG (center p)) (actualReesMonomial (center p) a)
      (reesAlgebra.monomialDegreeOne_mem_grade a.property.1) Nat.one_pos ≫
    originalFiniteProjectiveFirstAffineArrow p

theorem actual_original_global_selected_direction_pivot_open
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k)
    (a : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* N p j i s) :
    IsOpenImmersion (originalGlobalSelectedDirectionPivot p j i s a e) := by
  let x := Spec.map (CommRingCat.ofHom e.toRingHom)
  let y := Spec.map (CommRingCat.ofHom (includeChart (center p) a s))
  let v := Proj.awayι (ReesG (center p)) (actualReesMonomial (center p) a)
    (reesAlgebra.monomialDegreeOne_mem_grade a.property.1) Nat.one_pos
  let hX : IsIso x := by
    change IsIso ((Scheme.Spec.mapIso e.toCommRingCatIso.op).hom)
    infer_instance
  let hY : IsOpenImmersion y :=
    Scheme.isOpenImmersion_SpecMap_localizationAway
      (R := CommRingCat.of (actualReesChart (center p) a))
      (algebraMap (R k) (actualReesChart (center p) a) s)
  let hV : IsOpenImmersion v := by
    dsimp only [v]
    rw [← Proj.basicOpenIsoSpec_inv_ι]
    infer_instance
  let b := originalFiniteProjectiveFirstAffineArrow p
  let hB : IsOpenImmersion b := actual_original_finite_projective_first_affine_arrow_open p
  let _ : IsIso x := hX
  have hOpenX : IsOpenImmersion x := IsOpenImmersion.of_isIso x
  have hVB : IsOpenImmersion (v ≫ b) := @IsOpenImmersion.comp _ _ _ v b hV hB
  have hYVB : IsOpenImmersion (y ≫ v ≫ b) :=
    @IsOpenImmersion.comp _ _ _ y (v ≫ b) hY hVB
  exact @IsOpenImmersion.comp _ _ _ x (y ≫ v ≫ b) hOpenX hYVB

theorem actual_original_global_selected_direction_pivot_over_plane
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k)
    (a : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* N p j i s)
    (hCoe : ∀ f : R k, e (coefficient (center p) a s f) = cN p j i s f) :
    originalGlobalSelectedDirectionPivot p j i s a e ≫
      (originalFiniteProjectiveCenter p).blowupToBase =
      Spec.map (CommRingCat.ofHom (cN p j i s)) ≫ parameterization k := by
  let x := Spec.map (CommRingCat.ofHom e.toRingHom)
  let y := Spec.map (CommRingCat.ofHom (includeChart (center p) a s))
  let v := Proj.awayι (ReesG (center p)) (actualReesMonomial (center p) a)
    (reesAlgebra.monomialDegreeOne_mem_grade a.property.1) Nat.one_pos
  let b := originalFiniteProjectiveFirstAffineArrow p
  let π := (originalFiniteProjectiveCenter p).blowupToBase
  let hB := actual_original_finite_projective_first_affine_arrow_over_plane p
  have hV : v ≫ reesProjToBaseSpec (center p) =
      Spec.map (CommRingCat.ofHom (algebraMap (R k) (actualReesChart (center p) a))) :=
    reesActualChart_awayι_projToBaseSpec (center p) a
  have hV' : v ≫ (reesProjToBaseSpec (center p) ≫ parameterization k) =
      Spec.map (CommRingCat.ofHom (algebraMap (R k) (actualReesChart (center p) a))) ≫ parameterization k :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ parameterization k) hV)
  have hRing : e.toRingHom.comp (coefficient (center p) a s) = cN p j i s := RingHom.ext hCoe
  have hXY :
      x ≫ y ≫ Spec.map (CommRingCat.ofHom (algebraMap (R k) (actualReesChart (center p) a))) =
      Spec.map (CommRingCat.ofHom (cN p j i s)) := by
    dsimp only [x,y]
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,← Spec.map_comp,← CommRingCat.ofHom_comp]
    exact congrArg (fun g : R k →+* N p j i s => Spec.map (CommRingCat.ofHom g)) hRing
  change (x ≫ y ≫ v ≫ b) ≫ π = _
  calc
    _ = x ≫ y ≫ v ≫ (b ≫ π) :=
      (Category.assoc x (y ≫ v ≫ b) π).trans
        (congrArg (fun h => x ≫ h) ((Category.assoc y (v ≫ b) π).trans
          (congrArg (fun h => y ≫ h) (Category.assoc v b π))))
    _ = x ≫ y ≫ v ≫ (reesProjToBaseSpec (center p) ≫ parameterization k) :=
      congrArg (fun z => x ≫ y ≫ v ≫ z) hB
    _ = x ≫ y ≫ (Spec.map (CommRingCat.ofHom
      (algebraMap (R k) (actualReesChart (center p) a))) ≫ parameterization k) :=
      congrArg (fun z => x ≫ y ≫ z) hV'
    _ = (x ≫ y ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (R k) (actualReesChart (center p) a)))) ≫ parameterization k := by
        simp only [Category.assoc]
    _ = _ := congrArg (fun z => z ≫ parameterization k) hXY

private theorem same_pointEval (p : k × k) :
    (pointEval p.1 p.2).toRingHom = MvPolynomial.eval (markCoordinate p) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact (MvPolynomial.aeval_C _ c).trans (MvPolynomial.eval_C c).symm
  · intro i
    rw [show (pointEval p.1 p.2).toRingHom (MvPolynomial.X i) =
      (if i=0 then p.1 else p.2) from MvPolynomial.aeval_X _ i,MvPolynomial.eval_X]
    fin_cases i <;> rfl

def originalGlobalSelectedDirectionMark
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k)
    (a : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* N p j i s)
    (hs : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0) (t : k) :
    Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup :=
  Spec.map (CommRingCat.ofHom (localizedDirectionEval (p j) i (nativeCoeff (p j) i s) t
    (actual_direction_base_separator_nonzero (p j) i s hs t))) ≫
    originalGlobalSelectedDirectionPivot p j i s a e

theorem actual_original_global_selected_direction_mark_over_base
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k)
    (a : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* N p j i s)
    (hCoe : ∀ f : R k, e (coefficient (center p) a s f) = cN p j i s f)
    (hs : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0) (t : k) :
    originalGlobalSelectedDirectionMark p j i s a e hs t ≫
      (originalFiniteProjectiveCenter p).blowupToBase =
      originalPointX₀ (p j).1 (p j).2 := by
  let ρ := localizedDirectionEval (p j) i (nativeCoeff (p j) i s) t
    (actual_direction_base_separator_nonzero (p j) i s hs t)
  have hR : ρ.comp (cN p j i s) = (pointEval (p j).1 (p j).2).toRingHom := by
    apply RingHom.ext
    intro f
    calc
      _ = directionEval (p j) i t (nativeCoeff (p j) i f) :=
        actual_localized_direction_eval_on_coefficient (p j) i (nativeCoeff (p j) i s) t
          (actual_direction_base_separator_nonzero (p j) i s hs t) _
      _ = MvPolynomial.eval (markCoordinate (p j)) f :=
        actual_direction_eval_on_original_plane_coefficient (p j) i t f
      _ = _ := (DFunLike.congr_fun (same_pointEval (p j)) f).symm
  change (Spec.map (CommRingCat.ofHom ρ) ≫ originalGlobalSelectedDirectionPivot p j i s a e) ≫
    (originalFiniteProjectiveCenter p).blowupToBase = _
  rw [Category.assoc,actual_original_global_selected_direction_pivot_over_plane p j i s a e hCoe,
    ← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hR]
  rfl

/-- The literal ground coefficient map of this original selected chart.
This is the map used for the scalar coefficients in the rank roster. -/
abbrev originalGlobalSelectedDirectionGroundCoeff
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k) : k →+* N p j i s :=
  (cN p j i s).comp (MvPolynomial.C : k →+* R k)

abbrev originalGlobalFirstGround (p : ι → k × k) :
    (originalFiniteProjectiveCenter p).blowup ⟶ Spec (CommRingCat.of k) :=
  (originalFiniteProjectiveCenter p).blowupToBase ≫
    Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)

theorem actual_original_global_selected_direction_pivot_over_ground
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k)
    (a : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* N p j i s)
    (hCoe : ∀ f : R k, e (coefficient (center p) a s f) = cN p j i s f) :
    originalGlobalSelectedDirectionPivot p j i s a e ≫ originalGlobalFirstGround p =
      Spec.map (CommRingCat.ofHom (originalGlobalSelectedDirectionGroundCoeff p j i s)) := by
  let v := originalGlobalSelectedDirectionPivot p j i s a e
  let r := (originalFiniteProjectiveCenter p).blowupToBase
  let q := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
  let f := Spec.map (CommRingCat.ofHom (cN p j i s))
  have hv : v ≫ r = f ≫ parameterization k :=
    actual_original_global_selected_direction_pivot_over_plane p j i s a e hCoe
  have hp : parameterization k ≫ q =
      Spec.map (CommRingCat.ofHom (algebraMap k (R k))) :=
    originalParameterization_overCoefficients
  change v ≫ (r ≫ q) = _
  calc
    _ = (v ≫ r) ≫ q := (Category.assoc _ _ _).symm
    _ = (f ≫ parameterization k) ≫ q := congrArg (fun x => x ≫ q) hv
    _ = f ≫ (parameterization k ≫ q) := Category.assoc _ _ _
    _ = f ≫ Spec.map (CommRingCat.ofHom (algebraMap k (R k))) := congrArg (fun x => f ≫ x) hp
    _ = _ := (Spec.map_comp (CommRingCat.ofHom (algebraMap k (R k)))
      (CommRingCat.ofHom (cN p j i s))).symm

theorem actual_original_global_selected_direction_mark_closed
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k)
    (a : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* N p j i s)
    (hCoe : ∀ f : R k, e (coefficient (center p) a s f) = cN p j i s f)
    (hs : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0) (t : k) :
    IsClosedImmersion (originalGlobalSelectedDirectionMark p j i s a e hs t) := by
  let m := originalGlobalSelectedDirectionMark p j i s a e hs t
  let q := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
  have hM : m ≫ (originalFiniteProjectiveCenter p).blowupToBase =
      originalPointX₀ (p j).1 (p j).2 :=
    actual_original_global_selected_direction_mark_over_base p j i s a e hCoe hs t
  have hSection : m ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)) :=
    (Category.assoc m (originalFiniteProjectiveCenter p).blowupToBase q).symm.trans
      ((congrArg (fun z => z ≫ q) hM).trans (originalPointX₀_over_coefficients (p j).1 (p j).2))
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact isClosedImmersion_of_comp_eq_id (originalGlobalFirstGround p) m hSection

abbrev originalGlobalSelectedDirectionEval
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0) (t : k) :
    N p j i s →+* k :=
  localizedDirectionEval (p j) i (nativeCoeff (p j) i s) t
    (actual_direction_base_separator_nonzero (p j) i s hs t)

omit [Fintype ι] in
theorem actual_original_global_selected_direction_eval_slope
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0) (t : k) :
    originalGlobalSelectedDirectionEval p j i s hs t
      (localizedDirectionCoefficient (p j) i (nativeCoeff (p j) i s)
        (EPI.Incidence.Coble.PlaneBlowup.slope (p j) i)) = t :=
  (actual_localized_direction_eval_on_coefficient (p j) i (nativeCoeff (p j) i s) t
    (actual_direction_base_separator_nonzero (p j) i s hs t)
    (EPI.Incidence.Coble.PlaneBlowup.slope (p j) i)).trans
    ((actual_original_first_direction_mark k (p j) i t).2.2.2)

omit [Fintype ι] in
theorem actual_original_global_selected_direction_eval_ground
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k)
    (hs : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0) (t c : k) :
    originalGlobalSelectedDirectionEval p j i s hs t
      (originalGlobalSelectedDirectionGroundCoeff p j i s c) = c := by
  calc
    _ = directionEval (p j) i t (nativeCoeff (p j) i (MvPolynomial.C c)) :=
      actual_localized_direction_eval_on_coefficient (p j) i (nativeCoeff (p j) i s) t
        (actual_direction_base_separator_nonzero (p j) i s hs t) _
    _ = MvPolynomial.eval (markCoordinate (p j)) (MvPolynomial.C c) :=
      actual_direction_eval_on_original_plane_coefficient (p j) i t _
    _ = _ := MvPolynomial.eval_C c

/-- The actual points, not merely the maps of field rings, are distinct
on this same global selected pivot. -/
theorem actual_original_global_selected_direction_point_injective
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k)
    (a : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* N p j i s)
    (hs : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0) :
    Function.Injective (fun t : k =>
      originalGlobalSelectedDirectionMark p j i s a e hs t (⊥ : PrimeSpectrum k)) := by
  let v := originalGlobalSelectedDirectionPivot p j i s a e
  let q (t : k) := originalGlobalSelectedDirectionEval p j i s hs t
  let _ : IsOpenImmersion v := actual_original_global_selected_direction_pivot_open p j i s a e
  intro t t' h
  have hPoint (r : k) :
      originalGlobalSelectedDirectionMark p j i s a e hs r (⊥ : PrimeSpectrum k) =
        v (Spec.map (CommRingCat.ofHom (q r)) (⊥ : PrimeSpectrum k)) :=
    Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom (q r))) v (⊥ : PrimeSpectrum k)
  have he : Spec.map (CommRingCat.ofHom (q t)) (⊥ : PrimeSpectrum k) =
      Spec.map (CommRingCat.ofHom (q t')) (⊥ : PrimeSpectrum k) :=
    v.isOpenEmbedding.injective ((hPoint t).symm.trans (h.trans (hPoint t')))
  have hKer : RingHom.ker (q t) = RingHom.ker (q t') :=
    congrArg (fun z : PrimeSpectrum (N p j i s) => z.asIdeal) he
  let u := localizedDirectionCoefficient (p j) i (nativeCoeff (p j) i s)
    (EPI.Incidence.Coble.PlaneBlowup.slope (p j) i)
  let c := originalGlobalSelectedDirectionGroundCoeff p j i s t
  have ht : q t u = t := actual_original_global_selected_direction_eval_slope p j i s hs t
  have ht' : q t' u = t' := actual_original_global_selected_direction_eval_slope p j i s hs t'
  have hc (a : k) : q a c = t := actual_original_global_selected_direction_eval_ground p j i s hs a t
  have hm : u-c ∈ RingHom.ker (q t) := RingHom.mem_ker.mpr (by rw [map_sub,ht,hc,sub_self])
  have hm' : u-c ∈ RingHom.ker (q t') := hKer ▸ hm
  have hzero := RingHom.mem_ker.mp hm'
  rw [map_sub,ht',hc] at hzero
  exact (sub_eq_zero.mp hzero).symm


/-- A single actual original separator and both genuine pivots, with the
same other-mark ideal memberships and the actual ground and point data.
The chosen moving point is a closed point of the original official
global blowup and distinct slopes give distinct points. -/
theorem actual_original_finite_selected_global_direction_geometry
    (p : ι → k × k) (hp : Function.Injective p) (j : ι) :
    ∃ s : R k, s ≠ 0 ∧
      ∃ hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0,
        (∀ b : ι, b ≠ j → s ∈ markedIdeal (p b)) ∧
        ∃ (a : Fin 2 → actualReesIndex (center p))
          (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+* N p j i s),
          (∀ i, (a i).val = s * markedGenerator (p j) i) ∧
          (∀ i f, e i (coefficient (center p) (a i) s f) = cN p j i s f) ∧
          (∀ i, e i (includeChart (center p) (a i) s
            (reesChartRatio (center p) (a i) (a i.rev))) =
            localizedDirectionCoefficient (p j) i (nativeCoeff (p j) i s)
              (EPI.Incidence.Coble.PlaneBlowup.slope (p j) i)) ∧
          (∀ i : Fin 2,
            IsOpenImmersion (originalGlobalSelectedDirectionPivot p j i s (a i) (e i)) ∧
            originalGlobalSelectedDirectionPivot p j i s (a i) (e i) ≫ originalGlobalFirstGround p =
              Spec.map (CommRingCat.ofHom (originalGlobalSelectedDirectionGroundCoeff p j i s)) ∧
            (∀ t : k,
              IsClosedImmersion (originalGlobalSelectedDirectionMark p j i s (a i) (e i) hKeep t) ∧
              originalGlobalSelectedDirectionMark p j i s (a i) (e i) hKeep t ≫
                (originalFiniteProjectiveCenter p).blowupToBase =
                originalPointX₀ (p j).1 (p j).2) ∧
            Function.Injective (fun t : k =>
              originalGlobalSelectedDirectionMark p j i s (a i) (e i) hKeep t
                (⊥ : PrimeSpectrum k))) := by
  obtain ⟨s,hs,hKeep,hOther,a,e,hGen,hCoeff,hRatio⟩ :=
    actual_original_finite_ordered_marked_separator_charts_with_other_ideals p hp j
  refine ⟨s,hs,hKeep,hOther,a,e,hGen,hCoeff,hRatio,?_⟩
  intro i
  exact ⟨actual_original_global_selected_direction_pivot_open p j i s (a i) (e i),
    actual_original_global_selected_direction_pivot_over_ground p j i s (a i) (e i) (hCoeff i),
    fun t => ⟨actual_original_global_selected_direction_mark_closed p j i s (a i) (e i)
      (hCoeff i) hKeep t,actual_original_global_selected_direction_mark_over_base p j i s
        (a i) (e i) (hCoeff i) hKeep t⟩,
    actual_original_global_selected_direction_point_injective p j i s (a i) (e i) hKeep⟩


end
end BiranII.OriginalMovingDirectionGlobalSelectedPivot
