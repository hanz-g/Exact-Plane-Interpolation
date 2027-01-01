import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerOrderedData
import EPIPaperISexticOriginalCobleDVRActualGammaACoefficientNontrivial
import EPIPaperISexticOriginalCobleDVRSecondGlobalWIntegral

/-! Every nonempty open of the true integral original W meets the genuine Gamma_A base preimage.
Nonemptiness uses its actual ordered coefficient Spec and the actual surjective W-to-Gamma
projection, not a global Euler product or an abstract model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev a := originalCobleGammaConormalAChart K
private abbrev A := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (F : A K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K F
private abbrev B (F : A K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (originalCobleDVRActualGammaAFrameUnitOpen K F)

theorem original_Coble_W_nonempty_open_meets_actual_GammaA
    (F : A K) (r : Q K F) (H : (W K).Opens) (hH : (H : Set (W K)).Nonempty) :
    ∃ x : W K, x∈H ∧ q K x∈Set.range (a K) := by
  let _ : IsIntegral (W K) := originalCobleDVRSecondGlobalW_isIntegral K (v K)
  let _ : IsOpenImmersion (a K) := originalCobleGammaConormalAChart_isOpenImmersion K
  let _ : Nontrivial (B K F) := original_Coble_DVR_actual_GammaA_centre_coefficient_nontrivial K F
  let T := Spec (CommRingCat.of (B K F))
  let y : T := Classical.choice (inferInstance : Nonempty T)
  obtain ⟨x,hx⟩ := originalCobleDVRSecondGlobalW_projection_surjective K (v K) (a K (r.e.inv y))
  let S := (q K)⁻¹ᵁ (a K).opensRange
  have hS : (S : Set (W K)).Nonempty := ⟨x,
    (Scheme.Hom.mem_preimage (q K)).mpr (Scheme.Hom.mem_opensRange.mpr ⟨r.e.inv y,hx.symm⟩)⟩
  obtain ⟨z,hzH,hzS⟩ := nonempty_preirreducible_inter H.isOpen S.isOpen hH hS
  exact ⟨z,hzH,Scheme.Hom.mem_opensRange.mp ((Scheme.Hom.mem_preimage (q K)).mp hzS)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
