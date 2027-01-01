import EPIPaperISexticOriginalCobleOldSeparatorRange
import EPIPaperISexticOriginalCobleReesTotalSexticIdeal

/-! Send the selected left D₊(tT)∩π⁻¹D(s) to the actual affine
separator open used by the local Cartier theorem. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory TopologicalSpace BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev πL := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)

theorem originalCobleOldLeftSeparator_maps_to_actual_affine
    (t : actualReesIndex (J K)) (s : Poly₂ K) :
    ((πL K) ⁻¹ᵁ PrimeSpectrum.basicOpen s) ⊓
      Proj.basicOpen (reesAlgebra.grade (J K)) (actualReesMonomial (J K) t) ≤
      (originalCobleOldLeftEmbedding K) ⁻¹ᵁ (originalCobleOldSeparatorAffineOpen K t s).val := by
  let a := originalCobleOldReesAffineToLeft K t
  let _ : IsOpenImmersion a := by
    change IsOpenImmersion (Proj.awayι (reesAlgebra.grade (J K))
      (actualReesMonomial (J K) t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.one_pos)
    rw [← Proj.basicOpenIsoSpec_inv_ι]
    infer_instance
  let j := originalCobleOldLeftEmbedding K
  let W := (originalCobleOldSeparatorAffineOpen K t s).val
  let B := OriginalCobleOldReesChartRing K t
  let f : Poly₂ K →+* B := algebraMap _ _
  let c := CommRingCat.ofHom f
  have hR : a.opensRange =
      Proj.basicOpen (reesAlgebra.grade (J K)) (actualReesMonomial (J K) t) :=
    Proj.opensRange_awayι (reesAlgebra.grade (J K)) (actualReesMonomial (J K) t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.one_pos
  have hP : a ≫ πL K = Spec.map c := reesActualChart_awayι_projToBaseSpec (J K) t
  intro z hz
  have hza : z ∈ a.opensRange := (congrArg (fun O => z ∈ O) hR).mpr (Opens.mem_inf.mp hz).2
  obtain ⟨w,rfl⟩ := Scheme.Hom.mem_opensRange.mp hza
  have ha : (πL K) (a w) ∈ PrimeSpectrum.basicOpen s := (Opens.mem_inf.mp hz).1
  have hSpec : Spec.map c w ∈ PrimeSpectrum.basicOpen s := by
    have hw : (πL K) (a w) = Spec.map c w :=
      (Scheme.Hom.comp_apply a (πL K) w).symm.trans
        (congrArg (fun h : Spec (CommRingCat.of B) ⟶ affinePlane K => h w) hP)
    exact (congrArg (fun v : affinePlane K => v ∈ PrimeSpectrum.basicOpen s) hw).mp ha
  have hBasic : w ∈ PrimeSpectrum.basicOpen (f s) :=
    (congrArg (fun O => w ∈ O) (SpecMap_preimage_basicOpen c s)).mp hSpec
  have hOld : w ∈ (originalCobleOldReesAffineToGlued K t) ⁻¹ᵁ W :=
    (congrArg (fun O => w ∈ O) (originalCobleOldSeparatorAffineOpen_preimage K t s)).mpr hBasic
  change (a ≫ j) w ∈ W at hOld
  change j (a w) ∈ W
  exact (congrArg (fun y : OriginalCobleGluedOldArm K => y ∈ W)
    (Scheme.Hom.comp_apply a j w)).mp hOld

end EPIPaperISexticProj.E0AlgebraicSpecialization
