import EPIPaperISexticOriginalCobleOldLeftPunctureGeometry

/-! The inverse image of the original puncture on each actual nonzero
Rees chart in the old glued scheme is the basic open of the actual
coefficient of its homogeneous Rees index. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open OverOriginalPlane TwoOpenBase TwoOpenRees SupportOverlap
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OriginalCobleOldCoordinateCenter :=
  coordinateCenter (originalCobleOldRosterA K) (originalCobleOldRosterB K)

abbrev originalCobleOldReesAffineToLeft (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    Spec (CommRingCat.of (actualReesChart (OriginalCobleOldCoordinateCenter K) t)) ⟶
      OriginalCobleOldLeftReesArm K :=
  Proj.awayι (ReesG (OriginalCobleOldCoordinateCenter K))
    (actualReesMonomial (OriginalCobleOldCoordinateCenter K) t)
    (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1)

abbrev originalCobleOldReesAffineToGlued (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    Spec (CommRingCat.of (actualReesChart (OriginalCobleOldCoordinateCenter K) t)) ⟶
      OriginalCobleGluedOldArm K :=
  originalCobleOldReesAffineToLeft K t ≫ originalCobleOldLeftEmbedding K

theorem originalCobleOldReesAffine_preimage_puncture
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    originalCobleOldReesAffineToGlued K t ⁻¹ᵁ originalCobleOldDensePuncture K =
      PrimeSpectrum.basicOpen
        (algebraMap (Poly₂ K) (actualReesChart (OriginalCobleOldCoordinateCenter K) t) t.val) := by
  let a := originalCobleOldRosterA K
  let b := originalCobleOldRosterB K
  let I := originalCobleOldCenterIdeal K
  let J := OriginalCobleOldCoordinateCenter K
  let L := OriginalCobleOldLeftReesArm K
  let W := Spec (CommRingCat.of (actualReesChart J t))
  let u := originalCobleOldReesAffineToLeft K t
  let v := originalCobleOldLeftEmbedding K
  let P := originalCobleOldDensePuncture K
  let p := actualX₀Projection a b
  let U := indexedX₀CenterComplement a b
  let φ : Poly₂ K →+* actualReesChart J t := algebraMap _ _
  have hBase : baseOverlap I = U := originalTen_centerComplement_preimage_X₀ a b I rfl
  have hLeft : v ⁻¹ᵁ P = p ⁻¹ᵁ U :=
    (originalCobleOldLeftEmbedding_puncture_preimage K).trans
      (congrArg (fun V : (affinePlane K).Opens => p ⁻¹ᵁ V) hBase)
  have hProj : u ≫ p = Spec.map (CommRingCat.ofHom φ) :=
    reesActualChart_awayι_projToBaseSpec J t
  have hNative : (u ≫ v) ⁻¹ᵁ P = (Spec.map (CommRingCat.ofHom φ)) ⁻¹ᵁ U :=
    (Scheme.Hom.comp_preimage u v P).trans
      ((congrArg (fun V : L.Opens => u ⁻¹ᵁ V) hLeft).trans
        ((Scheme.Hom.comp_preimage u p U).symm.trans
          (congrArg (fun f : W ⟶ affinePlane K => f ⁻¹ᵁ U) hProj)))
  refine hNative.trans ?_
  apply Opens.ext
  ext x
  have hPoint (z : PrimeSpectrum (actualReesChart J t)) :
      (¬ PrimeSpectrum.comap φ z ∈ PrimeSpectrum.zeroLocus (J : Set (Poly₂ K))) ↔
        z ∈ PrimeSpectrum.basicOpen (φ t.val) := by
    rw [PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_basicOpen]
    change (¬ J ≤ z.asIdeal.comap φ) ↔ φ t.val ∉ z.asIdeal
    have hPrincipal : J.map φ = Ideal.span {φ t.val} := actualReesChart_ideal_principal J t
    rw [← Ideal.map_le_iff_le_comap, hPrincipal, Ideal.span_singleton_le_iff_mem]
  exact hPoint (show PrimeSpectrum (actualReesChart J t) from x)

end EPIPaperISexticProj.E0AlgebraicSpecialization
