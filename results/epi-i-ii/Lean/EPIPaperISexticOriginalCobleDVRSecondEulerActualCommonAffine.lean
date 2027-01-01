import EPIPaperISexticOriginalCobleDVRSecondPhysicalAxisChosen
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerProjection
import EPIPaperISexticOriginalCobleDVRSecondGammaCommonAffineRefinement
import EPIPaperISexticOriginalCobleGammaConormalAChartRange
import EPIPaperISexticOriginalCobleDVRFirstPhysicalUnitCutFramePrerequisites

/-! Refine a genuine mixed Γ_A/axis overlap point into one common
physical first-family affine. Both literal old plane denominator opens
and the original conductor-complement binary opening are retained. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra originalCobleGammaConormalAChart_isOpenImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev i := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev e := (originalCobleStrictTransformIsoSource K).hom
private abbrev a := originalCobleGammaConormalAChart K
private abbrev π := originalCobleDVRFirstProjection K (v K)
private abbrev d (j : Fin 3) := Proj.basicOpen (originalCobleDVRPlaneGrading K)
  (MvPolynomial.X j : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev j (b : Bool) : Fin 3 := if b then 1 else 2

abbrev originalCobleDVRSecondEulerActualCommonBinaryOpen (b : Bool) : (Proj (grade K)).Opens :=
  Proj.basicOpen (grade K) (formA K) ⊓ originalCobleDVRSecondPhysicalAxisBaseOpen K b

abbrev originalCobleDVRSecondEulerActualCommonPlaneOpen (b : Bool) : (originalCobleDVRPlane K).Opens :=
  d K 0 ⊓ d K (j b)

theorem originalCobleDVRSecondEulerActualCommonBinaryOpen_le_X (b : Bool) :
    originalCobleDVRSecondEulerActualCommonBinaryOpen K b ≤ Proj.basicOpen (grade K) (coordX K) :=
  inf_le_left.trans ((le_of_eq (originalCobleGammaBinaryCover_A_overlap K)).trans inf_le_left)

theorem originalCobleDVRSecondEulerActualCommonBinaryOpen_le_Z (b : Bool) :
    originalCobleDVRSecondEulerActualCommonBinaryOpen K b ≤ Proj.basicOpen (grade K) (coordZ K) :=
  inf_le_left.trans ((le_of_eq (originalCobleGammaBinaryCover_A_overlap K)).trans inf_le_right)

/-- Either choice of physical axis uses the same binary overlap. -/
theorem commonBinaryOpen_le_axis (b : Bool) :
    originalCobleDVRSecondEulerActualCommonBinaryOpen K b ≤
      Proj.basicOpen (grade K) (MvPolynomial.X (if b then 0 else 1 : Fin 2) : Poly K) := by
  cases b
  · exact originalCobleDVRSecondEulerActualCommonBinaryOpen_le_Z K false
  · exact originalCobleDVRSecondEulerActualCommonBinaryOpen_le_X K true

theorem originalCobleDVRSecondEulerActualCommonBinaryOpen_le_form (b : Bool) :
    originalCobleDVRSecondEulerActualCommonBinaryOpen K b ≤ Proj.basicOpen (grade K) (forms K (j b)) :=
  inf_le_right.trans (inf_le_right.trans ((le_of_eq (Proj.basicOpen_mul (grade K) (forms K (j b))
    (originalCobleGammaBranchPolynomialHomogeneous K))).trans inf_le_left))

theorem originalCobleDVRSecondEulerActualCommonBinaryOpen_le_P (b : Bool) :
    originalCobleDVRSecondEulerActualCommonBinaryOpen K b ≤
      Proj.basicOpen (grade K) (originalCobleGammaBranchPolynomialHomogeneous K) :=
  inf_le_right.trans (inf_le_right.trans ((le_of_eq (Proj.basicOpen_mul (grade K) (forms K (j b))
    (originalCobleGammaBranchPolynomialHomogeneous K))).trans inf_le_right))

theorem originalCobleDVRSecondEuler_actual_mixed_common_affine
    (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
    (b : Bool) (T : OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b)
    (x : G K) (hA : x∈(a K).opensRange)
    (hAxis : i K x∈T.r.U.val) :
    ∃ V : (Y K).affineOpens, V≤U K A ∧ V≤T.r.U ∧
      i K x∈V.val ∧
      (⊤≤(originalCobleDVRSecondAxisNativeToBinary K (v K) V)⁻¹ᵁ
        originalCobleDVRSecondEulerActualCommonBinaryOpen K b) ∧
      V.val≤(π K)⁻¹ᵁ originalCobleDVRSecondEulerActualCommonPlaneOpen K b := by
  let jA := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
  obtain ⟨z,hz⟩ := Scheme.Hom.mem_opensRange.mp hA
  have hR : x∈Set.range jA := ⟨Q.e.hom z,
    (Scheme.Hom.comp_apply Q.e.hom jA z).symm.trans ((congrArg (fun f => f z) Q.he).trans hz)⟩
  have hFirst : i K x∈(U K A).val :=
    (congrArg (fun O : Set (G K) => x∈O) (originalCobleDVRSecondCenterAffineChart_range K (v K) (U K A))).mp hR
  have hxA : x∈(e K) ⁻¹ᵁ Proj.basicOpen (grade K) (formA K) :=
    (congrArg (fun O => x∈O) (originalCobleGammaConormalAChart_range_binary K)).mp hA
  have hAxis' : x∈(e K) ⁻¹ᵁ originalCobleDVRSecondPhysicalAxisBaseOpen K b :=
    ((originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) T.r.U
      (originalCobleDVRSecondPhysicalAxisBaseOpen K b)).mp T.hV) hAxis
  let W := originalCobleDVRSecondEulerActualCommonBinaryOpen K b
  have hx : x∈(e K) ⁻¹ᵁ W := ⟨hxA,hAxis'⟩
  obtain ⟨V,h₀,h₁,hxV,hV⟩ := originalCobleDVRSecondGamma_common_first_affine_refinement K (v K)
    (U K A) T.r.U ((e K)⁻¹ᵁ W) x hx hFirst hAxis
  have hW := (originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) V W).mpr hV
  have hU : (U K A).val≤(π K)⁻¹ᵁ d K 0 :=
    original_Coble_DVR_unit_cut_le_plane_Xzero K (v K) (originalCobleActualGammaAFiniteEulerChart K).t (A.α*A.y)
  have hT : V.val≤(π K)⁻¹ᵁ originalCobleDVRSecondEulerActualCommonPlaneOpen K b := by
    rw [originalCobleDVRSecondEulerActualCommonPlaneOpen,Scheme.Hom.preimage_inf]
    exact le_inf ((show V.val≤(U K A).val from h₀).trans hU)
      ((show V.val≤T.r.U.val from h₁).trans T.hU)
  exact ⟨V,h₀,h₁,hxV,hW,hT⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
