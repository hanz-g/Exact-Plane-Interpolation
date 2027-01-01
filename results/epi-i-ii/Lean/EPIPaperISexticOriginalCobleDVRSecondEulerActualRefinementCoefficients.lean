import EPIPaperISexticOriginalCobleDVRSecondEulerActualCommonAffine

/-! The actual same-axis and mixed common coefficient conditions hold
on any already chosen smaller physical first affine, not just an
existentially selected common chart. This is essential when the
native W frame atlas has already fixed the literal restricted rows. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra originalCobleGammaConormalAChart_isOpenImmersion
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev j (V : (Y K).affineOpens) := originalCobleDVRSecondCenterAffineChart K (v K) V
private abbrev i := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev e := (originalCobleStrictTransformIsoSource K).hom
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev C := originalCobleGammaConormalAChart K
private abbrev X (j : Fin 3) := Proj.basicOpen (originalCobleDVRPlaneGrading K)
  (MvPolynomial.X j : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev π := originalCobleDVRFirstProjection K (v K)
private abbrev T (b : Bool) := OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b

theorem original_Coble_DVR_actual_native_binary_range_monotone
    {U V : (Y K).affineOpens} (h : V≤U) (B : (Proj (grade K)).Opens)
    (hB : ⊤≤(f K U)⁻¹ᵁ B) :
    ⊤≤(f K V)⁻¹ᵁ B :=
  (originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) V B).mpr
    (((i K).preimage_mono (show V.val≤U.val from h)).trans
      ((originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) U B).mp hB))

theorem original_Coble_DVR_GammaA_native_binary_range
    (A : D K) (r : Q K A) :
    ⊤≤(f K (U K A))⁻¹ᵁ Proj.basicOpen (grade K) (formA K) := by
  let J := j K (U K A)
  let E := r.e
  have h : E.inv≫C K=J := calc
    E.inv≫C K = E.inv≫(E.hom≫J) := congrArg (E.inv≫·) r.he.symm
    _ = (E.inv≫E.hom)≫J := (Category.assoc _ _ _).symm
    _ = J := by rw [E.inv_hom_id,Category.id_comp]
  apply (originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) (U K A)
    (Proj.basicOpen (grade K) (formA K))).mpr
  intro x hx
  have hx' : x∈Set.range J := (congrArg (fun S : Set (G K) => x∈S)
    (originalCobleDVRSecondCenterAffineChart_range K (v K) (U K A))).mpr hx
  obtain ⟨y,rfl⟩ := hx'
  have hy : J y∈(C K).opensRange := Scheme.Hom.mem_opensRange.mpr
    ⟨E.inv y,(Scheme.Hom.comp_apply E.inv (C K) y).symm.trans (congrArg (fun g => g y) h)⟩
  exact (congrArg (fun S => J y∈S) (originalCobleGammaConormalAChart_range_binary K)).mp hy

theorem original_Coble_DVR_actual_mixed_native_binary_range_of_refinement
    (A : D K) (r : Q K A) (b : Bool) (Z : T K b) (V : (Y K).affineOpens)
    (h₀ : V≤U K A) (h₁ : V≤Z.r.U) :
    ⊤≤(f K V)⁻¹ᵁ originalCobleDVRSecondEulerActualCommonBinaryOpen K b := by
  have hA := original_Coble_DVR_actual_native_binary_range_monotone K h₀
    (Proj.basicOpen (grade K) (formA K)) (original_Coble_DVR_GammaA_native_binary_range K A r)
  have hB := original_Coble_DVR_actual_native_binary_range_monotone K h₁
    (originalCobleDVRSecondPhysicalAxisBaseOpen K b) Z.hV
  rw [originalCobleDVRSecondEulerActualCommonBinaryOpen,Scheme.Hom.preimage_inf]
  exact le_inf hA hB

theorem original_Coble_DVR_actual_mixed_native_plane_range_of_refinement
    (A : D K) (b : Bool) (Z : T K b) (V : (Y K).affineOpens)
    (h₀ : V≤U K A) (h₁ : V≤Z.r.U) :
    V.val≤(π K)⁻¹ᵁ originalCobleDVRSecondEulerActualCommonPlaneOpen K b := by
  have hA : (U K A).val≤(π K)⁻¹ᵁ X K 0 :=
    original_Coble_DVR_unit_cut_le_plane_Xzero K (v K) (originalCobleActualGammaAFiniteEulerChart K).t (A.α*A.y)
  rw [originalCobleDVRSecondEulerActualCommonPlaneOpen,Scheme.Hom.preimage_inf]
  exact le_inf ((show V.val≤(U K A).val from h₀).trans hA)
    ((show V.val≤Z.r.U.val from h₁).trans Z.hU)

end EPIPaperISexticProj.E0AlgebraicSpecialization
