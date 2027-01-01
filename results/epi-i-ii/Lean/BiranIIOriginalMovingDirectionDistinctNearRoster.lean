import BiranIIOriginalMovingDirectionGlobalSelectedPivot
import BiranIIReesOverlapLocalization

/-! Distinct original near marks on the actual selected pair of Rees
charts. In particular the vertical point is not on the opposite pivot.
No new separator, chart or marking is chosen. -/
namespace BiranII.OriginalMovingDirectionDistinctNearRoster
open AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees BiranII EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Incidence.Coble.PlaneBlowup
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev N (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k) :=
  Localization.Away (nativeCoeff (p j) i s)

/-- The actual vertical mark at slope zero on pivot 1 lies outside
the image of pivot 0. Both pivots are the same selected actual pair. -/
theorem actual_original_selected_vertical_ne_opposite_pivot
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → actualReesIndex (center p))
    (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+* N p j i s)
    (hs : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (hRatio : ∀ i : Fin 2, e i (includeChart (center p) (a i) s
        (reesChartRatio (center p) (a i) (a i.rev))) =
      localizedDirectionCoefficient (p j) i (nativeCoeff (p j) i s)
        (EPI.Incidence.Coble.PlaneBlowup.slope (p j) i))
    (t : k) :
    originalGlobalSelectedDirectionMark p j 1 s (a 1) (e 1) hs 0 (⊥ : PrimeSpectrum k) ≠
      originalGlobalSelectedDirectionMark p j 0 s (a 0) (e 0) hs t (⊥ : PrimeSpectrum k) := by
  let b := originalFiniteProjectiveFirstAffineArrow p
  let v (i : Fin 2) :=
    Proj.awayι (ReesG (center p)) (actualReesMonomial (center p) (a i))
      (reesAlgebra.monomialDegreeOne_mem_grade (a i).property.1) Nat.one_pos
  let ρ (i : Fin 2) (r : k) := originalGlobalSelectedDirectionEval p j i s hs r
  let q (i : Fin 2) (r : k) : actualReesChart (center p) (a i) →+* k :=
    (ρ i r).comp ((e i).toRingHom.comp (includeChart (center p) (a i) s))
  let x (i : Fin 2) (r : k) : PrimeSpectrum (actualReesChart (center p) (a i)) :=
    Spec.map (CommRingCat.ofHom (q i r)) (⊥ : PrimeSpectrum k)
  let _ : IsOpenImmersion b := actual_original_finite_projective_first_affine_arrow_open p
  have hMap (i : Fin 2) (r : k) :
      Spec.map (CommRingCat.ofHom (ρ i r)) ≫
        Spec.map (CommRingCat.ofHom (e i).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (includeChart (center p) (a i) s)) =
        Spec.map (CommRingCat.ofHom (q i r)) := by
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have hMark (i : Fin 2) (r : k) :
      originalGlobalSelectedDirectionMark p j i s (a i) (e i) hs r =
        Spec.map (CommRingCat.ofHom (q i r)) ≫ v i ≫ b := by
    change Spec.map (CommRingCat.ofHom (ρ i r)) ≫
      Spec.map (CommRingCat.ofHom (e i).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (includeChart (center p) (a i) s)) ≫ v i ≫ b = _
    let x' := Spec.map (CommRingCat.ofHom (ρ i r))
    let y' := Spec.map (CommRingCat.ofHom (e i).toRingHom)
    let z' := Spec.map (CommRingCat.ofHom (includeChart (center p) (a i) s))
    change x' ≫ y' ≫ z' ≫ v i ≫ b = _
    have hA : (x' ≫ y' ≫ z') ≫ v i ≫ b = x' ≫ y' ≫ z' ≫ v i ≫ b :=
      (Category.assoc x' (y' ≫ z') (v i ≫ b)).trans
        (congrArg (fun g => x' ≫ g) (Category.assoc y' z' (v i ≫ b)))
    exact hA.symm.trans (congrArg (fun g => g ≫ v i ≫ b) (hMap i r))
  have hPoint (i : Fin 2) (r : k) :
      originalGlobalSelectedDirectionMark p j i s (a i) (e i) hs r (⊥ : PrimeSpectrum k) =
        b (v i (x i r)) := by
    rw [hMark i r]
    exact (Scheme.Hom.comp_apply _ _ _).trans (Scheme.Hom.comp_apply _ _ _)
  intro he
  have hv : v 1 (x 1 0) = v 0 (x 0 t) :=
    b.isOpenEmbedding.injective ((hPoint 1 0).symm.trans (he.trans (hPoint 0 t)))
  have hRange : v 1 (x 1 0) ∈ (v 0).opensRange :=
    ⟨x 0 t,hv.symm⟩
  have hBasic : v 1 (x 1 0) ∈ Proj.basicOpen (ReesG (center p))
      (actualReesMonomial (center p) (a 0)) := by
    have hOpen : (v 0).opensRange = Proj.basicOpen (ReesG (center p))
        (actualReesMonomial (center p) (a 0)) :=
      Proj.opensRange_awayι _ _ _ _
    exact Eq.mp (congrArg (fun U => v 1 (x 1 0) ∈ U) hOpen) hRange
  have hPre : x 1 0 ∈ (v 1) ⁻¹ᵁ Proj.basicOpen (ReesG (center p))
      (actualReesMonomial (center p) (a 0)) := hBasic
  have hOpen' : (v 1) ⁻¹ᵁ Proj.basicOpen (ReesG (center p))
      (actualReesMonomial (center p) (a 0)) =
      PrimeSpectrum.basicOpen (reesChartRatio (center p) (a 1) (a 0)) :=
    reesChartPreimage_isRatio (center p) (a 1) (a 0)
  have hBasic' : x 1 0 ∈ PrimeSpectrum.basicOpen (reesChartRatio (center p) (a 1) (a 0)) :=
    Eq.mp (congrArg (fun U => x 1 0 ∈ U) hOpen') hPre
  have hNot : reesChartRatio (center p) (a 1) (a 0) ∉ (x 1 0).asIdeal :=
    (PrimeSpectrum.mem_basicOpen _ _).mp hBasic'
  have hrev : (1 : Fin 2).rev = 0 := by decide
  have hr := hRatio 1
  rw [hrev] at hr
  have hZero : q 1 0 (reesChartRatio (center p) (a 1) (a 0)) = 0 :=
    (congrArg (ρ 1 0) hr).trans
      (actual_original_global_selected_direction_eval_slope p j 1 s hs 0)
  apply hNot
  change q 1 0 (reesChartRatio (center p) (a 1) (a 0)) ∈ (⊥ : Ideal k)
  exact Ideal.mem_bot.mpr hZero

/-- Normalize a nonzero vector by its first nonzero coordinate. -/
def originalNearPivot (d : k × k) : Fin 2 := by
  classical
  exact if d.1 = 0 then 1 else 0

def originalNearSlope (d : k × k) : k := by
  classical
  exact if d.1 = 0 then 0 else d.2 / d.1

def originalSelectedNearRayMark
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → actualReesIndex (center p))
    (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+* N p j i s)
    (hs : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (d : k × k) :
    Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup :=
  originalGlobalSelectedDirectionMark p j (originalNearPivot d) s
    (a (originalNearPivot d)) (e (originalNearPivot d)) hs (originalNearSlope d)

/-- A pairwise nonproportional original roster at this center consists
of distinct actual near points on the fixed global first blowup. -/
theorem actual_original_selected_near_ray_roster_injective
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → actualReesIndex (center p))
    (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+* N p j i s)
    (hs : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (hRatio : ∀ i : Fin 2, e i (includeChart (center p) (a i) s
        (reesChartRatio (center p) (a i) (a i.rev))) =
      localizedDirectionCoefficient (p j) i (nativeCoeff (p j) i s)
        (EPI.Incidence.Coble.PlaneBlowup.slope (p j) i))
    {J : Type z} (d : J → k × k)
    (hDistinct : ∀ b c : J, b ≠ c →
      (d b).1 * (d c).2 - (d b).2 * (d c).1 ≠ 0) :
    Function.Injective (fun b : J =>
      originalSelectedNearRayMark p j s a e hs (d b) (⊥ : PrimeSpectrum k)) := by
  classical
  have hAt (v : k × k) (i : Fin 2) (t : k)
      (hi : originalNearPivot v = i) (ht : originalNearSlope v = t) :
      originalSelectedNearRayMark p j s a e hs v (⊥ : PrimeSpectrum k) =
        originalGlobalSelectedDirectionMark p j i s (a i) (e i) hs t (⊥ : PrimeSpectrum k) :=
    congrArg₂ (fun (i : Fin 2) (t : k) =>
      originalGlobalSelectedDirectionMark p j i s (a i) (e i) hs t (⊥ : PrimeSpectrum k)) hi ht
  have hVertical (v : k × k) (hv : v.1 = 0) :
      originalSelectedNearRayMark p j s a e hs v (⊥ : PrimeSpectrum k) =
        originalGlobalSelectedDirectionMark p j 1 s (a 1) (e 1) hs 0 (⊥ : PrimeSpectrum k) :=
    hAt v 1 0 (ite_eq_left hv) (ite_eq_left hv)
  have hHorizontal (v : k × k) (hv : v.1 ≠ 0) :
      originalSelectedNearRayMark p j s a e hs v (⊥ : PrimeSpectrum k) =
        originalGlobalSelectedDirectionMark p j 0 s (a 0) (e 0) hs (v.2/v.1) (⊥ : PrimeSpectrum k) :=
    hAt v 0 (v.2/v.1) (ite_eq_right hv) (ite_eq_right hv)
  intro b c h
  by_contra hbc
  have hdet := hDistinct b c hbc
  by_cases hb : (d b).1 = 0
  · by_cases hc : (d c).1 = 0
    · exact hdet (by simp [hb,hc])
    · exact (actual_original_selected_vertical_ne_opposite_pivot p j s a e hs hRatio
        ((d c).2/(d c).1)) ((hVertical (d b) hb).symm.trans (h.trans (hHorizontal (d c) hc)))
  · by_cases hc : (d c).1 = 0
    · exact (actual_original_selected_vertical_ne_opposite_pivot p j s a e hs hRatio
        ((d b).2/(d b).1)) ((hVertical (d c) hc).symm.trans (h.symm.trans (hHorizontal (d b) hb)))
    · have hSlope : (d b).2 / (d b).1 = (d c).2 / (d c).1 :=
        actual_original_global_selected_direction_point_injective p j 0 s (a 0) (e 0) hs
          ((hHorizontal (d b) hb).symm.trans (h.trans (hHorizontal (d c) hc)))
      have hCross := (div_eq_div_iff hb hc).mp hSlope
      exact hdet (sub_eq_zero.mpr ((mul_comm _ _).trans hCross.symm))

end
end BiranII.OriginalMovingDirectionDistinctNearRoster
