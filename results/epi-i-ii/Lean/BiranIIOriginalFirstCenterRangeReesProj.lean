import BiranIIOriginalFirstCenterRangeReesTransport
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The comparison of the two actual local Rees presentations over the
same original product, with the true standard τ charts. No global gluing. -/
namespace BiranII.OriginalFirstCenterRangeReesProj
open BiranII.OriginalFirstCenterRangeReesTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))

variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

def originalFirstRangeReesProjIso :
    Proj (reesAlgebra.grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))) ≅ Proj (reesAlgebra.grade (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)))) :=
  Proj.mapIso (actualFirstRangeReesForward (v := v) (π := π) (hv := hv) (I := I)) (actualFirstRangeReesBackward (v := v) (π := π) (hv := hv) (I := I))
    (actual_first_range_rees_right_inverse (v := v) (π := π) (hv := hv) (I := I)) (actual_first_range_rees_left_inverse (v := v) (π := π) (hv := hv) (I := I))

private theorem range_grade_zero_readback :
    ((actualFirstRangeReesForward (v := v) (π := π) (hv := hv) (I := I)).gradedZeroRingHom).comp (algebraMap (Γ(pullback π (originalParameterProjection k), (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val)) ((reesAlgebra.grade (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)))) 0)) =
      (algebraMap (Polynomial A) ((reesAlgebra.grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))) 0)).comp (originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)).toRingHom := by
  let e := originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)
  apply RingHom.ext
  intro r
  apply Subtype.ext
  change (actualFirstRangeReesForward (v := v) (π := π) (hv := hv) (I := I)) (↑(algebraMap (Γ(pullback π (originalParameterProjection k), (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val)) ((reesAlgebra.grade (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)))) 0) r) :
    reesAlgebra (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)))) = (↑(algebraMap (Polynomial A) ((reesAlgebra.grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))) 0) (e r)) :
      reesAlgebra (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)))
  rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap]
  apply Subtype.ext
  change Polynomial.map e.toRingHom (Polynomial.C r) = Polynomial.C (e r)
  exact Polynomial.map_C e.toRingHom

theorem actual_first_range_proj_over_spec :
    (originalFirstRangeReesProjIso (v := v) (π := π) (hv := hv) (I := I)).hom ≫ (Proj.toSpecCoeff (R := Γ(pullback π (originalParameterProjection k), (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val)) (reesAlgebra.grade (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv))))) =
      (Proj.toSpecCoeff (R := Polynomial A) (reesAlgebra.grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)))) ≫ Spec.map (CommRingCat.ofHom (originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)).toRingHom) := by
  simp only [originalFirstRangeReesProjIso, Proj.mapIso_hom, Proj.toSpecCoeff_def, Category.assoc,
    Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    range_grade_zero_readback (v := v) (π := π) (hv := hv) (I := I)]

theorem actual_first_range_proj_over_original_product :
    ((originalFirstRangeReesProjIso (v := v) (π := π) (hv := hv) (I := I)).hom ≫ (Proj.toSpecCoeff (R := Γ(pullback π (originalParameterProjection k), (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val)) (reesAlgebra.grade (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)))))) ≫
      (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).property.fromSpec =
      (Proj.toSpecCoeff (R := Polynomial A) (reesAlgebra.grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)))) ≫ (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) := by
  rw [actual_first_range_proj_over_spec (v := v) (π := π) (hv := hv) (I := I), Category.assoc,
    actual_first_center_range_fromSpec (v := v) (π := π) (hv := hv)]

variable {ι : Type w} (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ l, p l ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (i : ι)

theorem actual_first_range_proj_tau_cartesian_iso
    [Finite ι] (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v) :
    let s := reesAlgebra.monomialDegreeOne (actual_first_range_tau_mem (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i)
      (avoid := avoid) (hI := hI) (hp := hp))
    let hs := reesAlgebra.monomialDegreeOne_mem_grade (actual_first_range_tau_mem (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i)
      (avoid := avoid) (hI := hI) (hp := hp))
    let F := actualFirstRangeReesForward (v := v) (π := π) (hv := hv) (I := I)
    let a := Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map F s))
    let d := Proj.awayι (reesAlgebra.grade (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)))) s hs (by decide : 0 < (1 : ℕ))
    let d' := Proj.awayι (reesAlgebra.grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))) (F s) (F.map_mem hs) (by decide : 0 < (1 : ℕ))
    F s = reesAlgebra.monomialDegreeOne (actual_first_center_chart_tau_mem (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i)
      (avoid := avoid) (hI := hI) (hp := hp)) ∧
      IsPullback a d' d (originalFirstRangeReesProjIso (v := v) (π := π) (hv := hv) (I := I)).hom ∧ IsIso a := by
  intro s hs F a d d'
  let P := originalFirstRangeReesProjIso (v := v) (π := π) (hv := hv) (I := I)
  let hIr := HomogeneousIdeal.irrelevant_le_map_of_surjective F (actual_first_range_rees_right_inverse (v := v) (π := π) (hv := hv) (I := I)).surjective
  have hP : P.hom = Proj.map F hIr :=
    Proj.mapIso_hom F (actualFirstRangeReesBackward (v := v) (π := π) (hv := hv) (I := I)) (actual_first_range_rees_right_inverse (v := v) (π := π) (hv := hv) (I := I)) (actual_first_range_rees_left_inverse (v := v) (π := π) (hv := hv) (I := I))
  have hd : d' ≫ P.hom = a ≫ d :=
    (congrArg (d' ≫ ·) hP).trans (Proj.awayι_comp_map F hIr (by decide : 0 < (1 : ℕ)) s hs)
  have hCart : IsPullback a d' d P.hom := by
    apply IsOpenImmersion.isPullback _ _ _ _ hd
    dsimp only [d, d']
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι, hP]
    exact Proj.map_preimage_basicOpen F hIr s
  exact ⟨actual_first_range_rees_tau_readback (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i)
      (avoid := avoid) (hI := hI) (hp := hp),
    hCart, hCart.isIso_fst_of_isIso P.isIso_hom⟩

end
end BiranII.OriginalFirstCenterRangeReesProj
