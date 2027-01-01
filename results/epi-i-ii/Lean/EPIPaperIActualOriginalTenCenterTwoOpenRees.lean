import EPIPaperIActualOriginalTenCenterTwoOpenBase
import EPIPaperIActualOriginalTenCenterX0SupportOverlap
import EPIPaperIActualOriginalTenCenterX0ReesOverPlane
import BiranIIOriginalAbsoluteFirstCenterOffSupportProj

/-! Actual source diagram for the two-open gluing: the X₀ Rees arm, the
identity off-center arm, and the restriction of the same Rees projection
to the true base overlap. Both legs are cartesian. No global scheme is defined. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open OverOriginalPlane SupportOverlap TwoOpenBase

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev actualX₀Rees (a b : Fin 10 → K) :=
  Proj (reesAlgebra.grade (coordinateCenter a b))

abbrev actualX₀Projection (a b : Fin 10 → K) :
    actualX₀Rees a b ⟶ affinePlane K :=
  BiranII.reesProjToBaseSpec (coordinateCenter a b)

abbrev sourceOverlap (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData) :
    (actualX₀Rees a b).Opens :=
  actualX₀Projection a b ⁻¹ᵁ baseOverlap I

abbrev overlapProjection (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData) :
    (sourceOverlap a b I).toScheme ⟶ (baseOverlap I).toScheme :=
  morphismRestrict (actualX₀Projection a b) (baseOverlap I)

abbrev sourceOverlapLeft (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData) :=
  (sourceOverlap a b I).ι

abbrev sourceOverlapRight (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData) :=
  overlapProjection a b I ≫ baseOverlapRight I

/-- The exact structural restriction of the same marked Rees projection
is an iso on the original base overlap. -/
theorem overlapProjection_isIso (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    IsIso (overlapProjection a b I) := by
  let J : Ideal (Poly₂ K) := coordinateCenter a b
  let W : (affinePlane K).Opens := baseOverlap I
  have he : W = indexedX₀CenterComplement a b :=
    originalTen_centerComplement_preimage_X₀ a b I hI
  have hd : Disjoint (W : Set (affinePlane K)) (PrimeSpectrum.zeroLocus (J : Set (Poly₂ K))) := by
    rw [he]
    change Disjoint (PrimeSpectrum.zeroLocus (J : Set (Poly₂ K)))ᶜ
      (PrimeSpectrum.zeroLocus (J : Set (Poly₂ K)))
    exact Set.disjoint_left.mpr (fun _ hx hz => hx hz)
  have hRing : (reesAlgebra.gradeZeroEquiv J).toRingHom =
      algebraMap (Poly₂ K) (reesAlgebra.grade J 0) :=
    RingHom.ext (reesAlgebra.gradeZeroEquiv_apply J)
  have hBase : BiranII.reesProjToBaseSpec J =
      Proj.toSpecCoeff (R := Poly₂ K) (reesAlgebra.grade J) := by
    change Proj.toSpecZero (reesAlgebra.grade J) ≫
        Spec.map (CommRingCat.ofHom (reesAlgebra.gradeZeroEquiv J).toRingHom) =
      Proj.toSpecZero (reesAlgebra.grade J) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (Poly₂ K) (reesAlgebra.grade J 0)))
    exact congrArg (fun e : Poly₂ K →+* reesAlgebra.grade J 0 =>
      Proj.toSpecZero (reesAlgebra.grade J) ≫ Spec.map (CommRingCat.ofHom e)) hRing
  have hIso : IsIso (morphismRestrict (Proj.toSpecCoeff (R := Poly₂ K) (reesAlgebra.grade J)) W) :=
    BiranII.OriginalAbsoluteFirstCenterOffSupportProj.actual_affine_rees_restrict_isIso_of_disjoint_zero_locus
      J W hd
  change IsIso (morphismRestrict (BiranII.reesProjToBaseSpec J) W)
  exact Eq.mpr (congrArg (fun f : Proj (reesAlgebra.grade J) ⟶ affinePlane K =>
    IsIso (morphismRestrict f W)) hBase) hIso

theorem sourceOverlapLeft_isPullback (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData) :
    IsPullback (overlapProjection a b I) (sourceOverlapLeft a b I)
      (baseOverlapLeft I) (actualX₀Projection a b) :=
  isPullback_morphismRestrict (actualX₀Projection a b) (baseOverlap I)

theorem sourceOverlapRight_isPullback (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    IsPullback (overlapProjection a b I) (sourceOverlapRight a b I)
      (baseOverlapRight I) (𝟙 (Scheme.Opens.toScheme (X := originalPlane K) (centerComplement I))) := by
  let _ : IsIso (overlapProjection a b I) := overlapProjection_isIso a b I hI
  exact IsPullback.of_horiz_isIso ⟨(Category.comp_id (sourceOverlapRight a b I)).symm⟩

/-- The two actual overlap inclusions have equal structural compositions to
the same original projective plane. The left leg retains the verified
original coordinate Rees projection. -/
theorem actualSourceOverlap_over_originalPlane (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData) :
    sourceOverlapLeft a b I ≫ coordinateReesToPlane a b =
      sourceOverlapRight a b I ≫ (Scheme.Opens.ι (X := originalPlane K) (centerComplement I)) := by
  let j := sourceOverlapLeft a b I
  let q := actualX₀Projection a b
  let r := overlapProjection a b I
  let w := baseOverlapLeft I
  let s := baseOverlapRight I
  let v := (Scheme.Opens.ι (X := originalPlane K) (centerComplement I))
  let φ := parameterization K
  have h₁ : r ≫ w = j ≫ q := (sourceOverlapLeft_isPullback a b I).w
  have h₂ : s ≫ v = w ≫ φ := (baseOverlap_isPullback I).w
  change j ≫ (q ≫ φ) = (r ≫ s) ≫ v
  calc
    _ = (j ≫ q) ≫ φ := (Category.assoc _ _ _).symm
    _ = (r ≫ w) ≫ φ := congrArg (fun m => m ≫ φ) h₁.symm
    _ = r ≫ (w ≫ φ) := Category.assoc _ _ _
    _ = r ≫ (s ≫ v) := congrArg (fun m => r ≫ m) h₂.symm
    _ = _ := (Category.assoc _ _ _).symm

end
end EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
