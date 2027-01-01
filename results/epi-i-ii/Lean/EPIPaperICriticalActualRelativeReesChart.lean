import EPIPaperICriticalActualRelativeTenMarkCenter
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! The actual Proj chart of the full relative ten-marked Rees ideal,
cut by the same mark-i separator. Its original base map, ratio and formal
base parameter all stay on that chart. -/
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeTenMarkCenter
noncomputable section

variable {k : Type*} [Field k]

abbrev denominator (p : Marks k) (i : Fin 10) (a : Fin 2) : Plane k :=
  separator p i * axis p i a

abbrev degreeOne (p : Marks k) (i : Fin 10) (a : Fin 2) : reesAlgebra (center p) :=
  reesAlgebra.monomialDegreeOne (denominator_mem_center p i a)

theorem degreeOne_mem (p : Marks k) (i : Fin 10) (a : Fin 2) :
    degreeOne p i a ∈ reesAlgebra.grade (center p) 1 :=
  reesAlgebra.monomialDegreeOne_mem_grade (denominator_mem_center p i a)

abbrev Chart (p : Marks k) (i : Fin 10) (a : Fin 2) :=
  Away (reesAlgebra.grade (center p)) (degreeOne p i a)

abbrev coeff (p : Marks k) (i : Fin 10) (a : Fin 2) : Plane k →+* Chart p i a :=
  @algebraMap (Plane k) (Chart p i a) _ _
    (HomogeneousLocalization.algebra (reesAlgebra.grade (center p)) (Submonoid.powers (degreeOne p i a)))

def projection (p : Marks k) :
    Proj (reesAlgebra.grade (center p)) ⟶ Spec (CommRingCat.of (Plane k)) :=
  Proj.toSpecCoeff (reesAlgebra.grade (center p))

def inclusion (p : Marks k) (i : Fin 10) (a : Fin 2) :
    Spec (CommRingCat.of (Chart p i a)) ⟶ Proj (reesAlgebra.grade (center p)) :=
  Proj.awayι (reesAlgebra.grade (center p)) (degreeOne p i a)
    (degreeOne_mem p i a) Nat.one_pos

theorem inclusion_projection (p : Marks k) (i : Fin 10) (a : Fin 2) :
    inclusion p i a ≫ projection p = Spec.map (CommRingCat.ofHom (coeff p i a)) :=
  Proj.awayι_toSpecCoeff (reesAlgebra.grade (center p)) (degreeOne_mem p i a) Nat.one_pos

/-- The true degree-zero homogeneous fraction ((s·axis_b)Z)/((s·axis_a)Z). -/
def ratio (p : Marks k) (i : Fin 10) (a b : Fin 2) : Chart p i a :=
  Away.mk (reesAlgebra.grade (center p)) (degreeOne_mem p i a) 1
    (degreeOne p i b) (by simpa using degreeOne_mem p i b)

private theorem original_homogeneous_ratio (p : Marks k) (i : Fin 10) (a b : Fin 2) :
    coeff p i a (denominator p i a) * ratio p i a b = coeff p i a (denominator p i b) := by
  let S := Localization.Away (denominator p i a)
  let : Algebra (Plane k) (Chart p i a) :=
    HomogeneousLocalization.algebra (reesAlgebra.grade (center p)) (Submonoid.powers (degreeOne p i a))
  let e : Chart p i a ≃ₐ[Plane k] ((center p).affineBlowup (denominator p i a) S) :=
    reesAlgebra.awayEquivAffineBlowup S (denominator_mem_center p i a)
  have hc (f : Plane k) : e (coeff p i a f) =
      algebraMap (Plane k) ((center p).affineBlowup (denominator p i a) S) f := by
    change e (algebraMap (Plane k) (Chart p i a) f) =
      algebraMap (Plane k) ((center p).affineBlowup (denominator p i a) S) f
    exact AlgEquiv.commutes (R := Plane k) (A₁ := Chart p i a)
      (A₂ := ((center p).affineBlowup (denominator p i a) S)) e f
  have hr : (e (ratio p i a b) : S) =
      TauCeti.Localization.divBy (denominator p i b) (denominator p i a) :=
    congrArg Subtype.val
      (reesAlgebra.awayEquivAffineBlowup_apply_mk_monomialDegreeOne S
        (denominator_mem_center p i a) (denominator_mem_center p i b))
  apply e.injective
  rw [map_mul, hc, hc]
  apply Subtype.ext
  change algebraMap (Plane k) S (denominator p i a) * (e (ratio p i a b) : S) =
    algebraMap (Plane k) S (denominator p i b)
  rw [hr]
  exact TauCeti.Localization.algebraMap_mul_divBy (S := S) (denominator p i b) (denominator p i a)

abbrev Cut (p : Marks k) (i : Fin 10) (a : Fin 2) :=
  Localization.Away (coeff p i a (separator p i))

abbrev cutMap (p : Marks k) (i : Fin 10) (a : Fin 2) : Chart p i a →+* Cut p i a :=
  algebraMap (Chart p i a) (Cut p i a)

abbrev cutCoeff (p : Marks k) (i : Fin 10) (a : Fin 2) : Plane k →+* Cut p i a :=
  (cutMap p i a).comp (coeff p i a)

/-- The label-i refinement forces exactly the original label-i centre. -/
theorem center_on_cut (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) :
    (center p).map (cutCoeff p i a) = (mark p i).map (cutCoeff p i a) :=
  center_map_on_separator p hp i (cutCoeff p i a)
    (IsLocalization.Away.algebraMap_isUnit (S := Cut p i a) (coeff p i a (separator p i)))

/-- On the actual chart, after inverting only s_i, the original
transverse coordinate pulls back as u_base * v_base/u_base. -/
theorem ratio_on_cut (p : Marks k) (i : Fin 10) (a b : Fin 2) :
    cutCoeff p i a (axis p i a) * cutMap p i a (ratio p i a b) =
      cutCoeff p i a (axis p i b) := by
  have h := congrArg (cutMap p i a) (original_homogeneous_ratio p i a b)
  simp only [denominator, map_mul] at h
  change
    (cutCoeff p i a (separator p i) * cutCoeff p i a (axis p i a)) *
      cutMap p i a (ratio p i a b) =
    cutCoeff p i a (separator p i) * cutCoeff p i a (axis p i b) at h
  rw [mul_assoc] at h
  exact (IsLocalization.Away.algebraMap_isUnit (S := Cut p i a)
    (coeff p i a (separator p i))).mul_left_cancel h

def cutInclusion (p : Marks k) (i : Fin 10) (a : Fin 2) :
    Spec (CommRingCat.of (Cut p i a)) ⟶ Proj (reesAlgebra.grade (center p)) :=
  Spec.map (CommRingCat.ofHom (cutMap p i a)) ≫ inclusion p i a

theorem cutInclusion_projection (p : Marks k) (i : Fin 10) (a : Fin 2) :
    cutInclusion p i a ≫ projection p = Spec.map (CommRingCat.ofHom (cutCoeff p i a)) := by
  rw [cutInclusion, Category.assoc, inclusion_projection, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- Actual stalk at the image of this very marked Rees cut, compared
with the local ring at the very same prime of the cut affine chart. -/
def cutStalkIso (p : Marks k) (i : Fin 10) (a : Fin 2)
    (x : PrimeSpectrum (Cut p i a)) :
    (Proj (reesAlgebra.grade (center p))).presheaf.stalk (cutInclusion p i a x) ≅
      CommRingCat.of (Localization.AtPrime x.asIdeal) := by
  let D : CommRingCat := CommRingCat.of (Chart p i a)
  let σ : Spec (CommRingCat.of (Cut p i a)) ⟶ Spec D :=
    Spec.map (CommRingCat.ofHom (cutMap p i a))
  let : IsOpenImmersion σ := Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := D) (coeff p i a (separator p i))
  let : IsOpenImmersion (inclusion p i a) := by
    unfold inclusion
    rw [← Proj.basicOpenIsoSpec_inv_ι]
    infer_instance
  have hCut : IsOpenImmersion (cutInclusion p i a) := by
    change IsOpenImmersion (σ ≫ inclusion p i a)
    infer_instance
  letI : IsIso ((cutInclusion p i a).stalkMap x) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := cutInclusion p i a)).mp hCut).2 x
  exact asIso ((cutInclusion p i a).stalkMap x) ≪≫ Spec.stalkIso (CommRingCat.of (Cut p i a)) x

/-- This is the same coefficient map carrying t from the marked DVR.
It is not the homogeneous grading variable or the exceptional generator. -/
def cutBaseMap (p : Marks k) (i : Fin 10) (a : Fin 2) : Base k →+* Cut p i a :=
  (cutCoeff p i a).comp (MvPolynomial.C : Base k →+* Plane k)

theorem cutBaseMap_t (p : Marks k) (i : Fin 10) (a : Fin 2) :
    cutBaseMap p i a PowerSeries.X = cutCoeff p i a (MvPolynomial.C (PowerSeries.X : Base k)) :=
  rfl

end
end EPIPaperI.CriticalActualRelativeReesChart
