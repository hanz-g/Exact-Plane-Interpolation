import EPIPaperISexticOriginalCobleDVRSecondEulerActualRefinementCoefficients

/-! The physical reference Gamma_A chosen first affine is exactly
the intersection of the two true binary base axes on original Gamma.
This equality is on Gamma itself, not the exceptional W. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra originalCobleGammaConormalAChart_isOpenImmersion
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev e := (originalCobleStrictTransformIsoSource K).hom
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
variable (A : D K)
private abbrev Q := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev B := Proj.basicOpen (grade K) (formA K)
private abbrev Z (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev W := (c K) ⁻¹ᵁ (U K A).val
private abbrev J := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)

theorem original_Coble_DVR_second_actual_GammaA_full_binary_open (r : Q K A) :
    W K A=(e K)⁻¹ᵁ B K := by
  apply le_antisymm
  · exact (originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) (U K A) (B K)).mp
      (original_Coble_DVR_GammaA_native_binary_range K A r)
  · intro x hx
    obtain ⟨y,hy⟩ := Scheme.Hom.mem_opensRange.mp
      ((congrArg (fun V => x∈V) (originalCobleGammaConormalAChart_range_binary K)).mpr hx)
    have hb : J K A (r.e.hom y)=x :=
      (Scheme.Hom.comp_apply r.e.hom (J K A) y).symm.trans
        ((congrArg (fun z => z y) r.he).trans hy)
    exact (congrArg (fun V : Set (G K) => x∈V)
      (originalCobleDVRSecondCenterAffineChart_range K (v K) (U K A))).mp
        ⟨r.e.hom y,hb⟩

theorem original_Coble_DVR_second_actual_GammaA_full_binary_axis_overlap (r : Q K A) :
    W K A=(e K)⁻¹ᵁ Z K 0 ⊓ (e K)⁻¹ᵁ Z K 1 := by
  have h : B K=Z K 0⊓Z K 1 := originalCobleGammaBinaryCover_A_overlap K
  exact (original_Coble_DVR_second_actual_GammaA_full_binary_open K A r).trans
    (by rw [h,Scheme.Hom.preimage_inf])

end EPIPaperISexticProj.E0AlgebraicSpecialization
