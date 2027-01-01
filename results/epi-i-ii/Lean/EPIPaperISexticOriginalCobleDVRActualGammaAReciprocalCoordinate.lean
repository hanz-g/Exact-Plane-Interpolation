import EPIPaperISexticOriginalCobleDVRActualGammaAFrameUnitSections

/-! The true Γ_A coefficient is the same original restricted binary
coordinate y. It is a unit, and its actual inverse reads the literal
original reciprocal aChartTInv under the existing Γ_A scheme ring
equivalence, not an independently chosen coordinate. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : A₀ K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev D (A : A₀ K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev q (A : A₀ K) := Ideal.Quotient.mk ((originalCobleDVRSecondCenter K (v K)).ideal (U K A))
private abbrev s (A : A₀ K) := originalCobleDVRActualGammaAFrameUnitSection K A
private abbrev Y (A : A₀ K) := q K A (s K A A.y)

omit [CharZero K] [IsAlgClosed K] in
private theorem original_aChartT_unit : IsUnit (aChartT K : SrcA K) := by
  let y : SrcA K := aChartT K
  let x : SrcA K := aChartTInv K
  have hxy : y*x=1 := aChartT_mul_inv K
  exact isUnit_iff_exists_inv.mpr ⟨x,hxy⟩

theorem originalCobleDVRActualGammaA_y_isUnit (A : A₀ K) : IsUnit (Y K A) := by
  obtain ⟨e,hRead,_⟩ := originalCobleDVRActualGammaAFrameUnitSection_original_coefficient_iso K A
  have he : e (Y K A)=aChartT K := (hRead A.y).trans A.param
  have h : IsUnit (aChartT K) := original_aChartT_unit K
  have h' : IsUnit (e (Y K A)) := (congrArg IsUnit he).mpr h
  exact (congrArg IsUnit (e.symm_apply_apply (Y K A))).mp (h'.map e.symm.toRingHom)

def originalCobleDVRActualGammaAReciprocalCoordinate (A : A₀ K) : D K A :=
  ↑((originalCobleDVRActualGammaA_y_isUnit K A).unit⁻¹)

theorem originalCobleDVRActualGammaA_reciprocal_mul_y (A : A₀ K) :
    originalCobleDVRActualGammaAReciprocalCoordinate K A * Y K A=1 := by
  let u := (originalCobleDVRActualGammaA_y_isUnit K A).unit
  have hu : (u : D K A)=Y K A := (originalCobleDVRActualGammaA_y_isUnit K A).unit_spec
  change (↑(u⁻¹) : D K A)*Y K A=1
  exact (congrArg (fun z => (↑(u⁻¹) : D K A)*z) hu).symm.trans (Units.inv_mul u)

theorem originalCobleDVRActualGammaA_reciprocal_coordinate_original_read
    (A : A₀ K) :
    ∃ e : D K A ≃+* SrcA K,
      e (Y K A)=aChartT K ∧
      e (originalCobleDVRActualGammaAReciprocalCoordinate K A)=aChartTInv K ∧
      Spec.map (CommRingCat.ofHom e.toRingHom)≫originalCobleDVRSecondCenterAffineChart K (v K) (U K A)=
        originalCobleGammaConormalAChart K := by
  obtain ⟨e,hRead,hΓ⟩ := originalCobleDVRActualGammaAFrameUnitSection_original_coefficient_iso K A
  let x := originalCobleDVRActualGammaAReciprocalCoordinate K A
  have hy : e (Y K A)=aChartT K := (hRead A.y).trans A.param
  have hxy : e x*aChartT K=1 := (congrArg (fun z => e x*z) hy).symm.trans
    ((map_mul e _ _).symm.trans ((congrArg e (originalCobleDVRActualGammaA_reciprocal_mul_y K A)).trans (map_one e)))
  have hu : IsUnit (aChartT K) := original_aChartT_unit K
  have hx : e x=aChartTInv K := hu.mul_right_cancel
    (hxy.trans ((mul_comm (aChartTInv K) (aChartT K)).trans (aChartT_mul_inv K)).symm)
  exact ⟨e,hy,hx,hΓ⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
