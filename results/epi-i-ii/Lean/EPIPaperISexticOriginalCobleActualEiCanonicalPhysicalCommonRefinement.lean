import EPIPaperISexticOriginalCobleActualEulerPhysicalCommonData
import EPIPaperISexticOriginalCobleDVRSecondActualEulerPrescribedContact
import EPIPaperISexticOriginalCobleDVRSecondEiCofinalWOpenFactor
import EPIPaperISexticOriginalCobleWCanonicalGammaAFiniteRawTargetFrame
import EPIPaperISexticOriginalCobleWCanonicalActualFramedPolynomialCells

/-! The same true finite physical cell and its cofinal common
localization, independent of the weighted Hom, cubic, or scalar.
The actual canonical physical datum is exactly the cell intersection
with the inverse image of the fixed native Q.s row. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualAffinePolynomialCommonRefinement EPI.ActualAffineRefinementCoefficientNaturality
open EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private abbrev hT₁ : (T K).val≤T₁ K :=
  (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K) (Q K).s).ge
private abbrev w := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev idx (b : Bool) (i : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
private abbrev a (b : Bool) (i : Fin 10) := originalCobleEulerAllBranchParameter K (idx b i)
private abbrev D (b : Bool) (i : Fin 10) := originalCobleActualEulerBranchDenominator K (idx b i)
private abbrev z₀ : Spec (CommRingCat.of K) := ⟨⊥,Ideal.isPrime_bot⟩
private abbrev p₀ : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev P₀ (d t : ℕ) : OriginalCobleActualWPolynomialFrameChart K (v K) d t :=
  originalCobleWCanonicalActualFramedPolynomialCell K d t p₀
private abbrev C (i : Fin 10) (d t : ℕ) (b : Bool) :=
  originalCobleActualEulerPrescribedContactRefinement K d t (P₀ K d t) b i
private abbrev V₀ (d : ℕ) (x : F K) (hx : x∈(U K).val) :=
  (originalCobleActualWCanonicalGammaAFinitePhysicalData K d x hx).physical
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D

theorem original_coble_actual_GammaA_canonical_finite_physical_open_eq
    (d t : ℕ) (x : F K) (hx : x∈(U K).val) :
    V₀ K d x hx=(P₀ K d t).U ⊓ (w K)⁻¹ᵁ (T₁ K) := rfl

theorem exists_original_coble_actual_Ei_canonical_physical_common_refinement
    (G : OriginalCobleActualEulerPhysicalCommonData K) (i : Fin 10) (d t : ℕ) (b : Bool)
    (r : C K i d t b) :
    let P := P₀ K d t
    let V := V₀ K d G.x G.hx
    let R := r.r.chart.A.val
    ∃ g : Spec (CommRingCat.of (L K r.data.d)) ⟶ V.toScheme,
      g≫V.ι=originalCobleWPolynomialCommonRefinementArrow K r.data.d P.affine≫P.U.ι ∧
      r.data.f≫R.ι=(g≫V.ι)≫w K := by
  let P := P₀ K d t
  let V := V₀ K d G.x G.hx
  let R := r.r.chart.A.val
  let q := originalCobleWPolynomialCommonRefinementArrow K r.data.d P.affine
  let hT := r.leT.trans (hT₁ K)
  have hV : V=P.U ⊓ (w K)⁻¹ᵁ (T₁ K) :=
    original_coble_actual_GammaA_canonical_finite_physical_open_eq K d t G.x G.hx
  change ∃ g : Spec (CommRingCat.of (L K r.data.d)) ⟶ V.toScheme,
    g≫V.ι=q≫P.U.ι ∧ r.data.f≫R.ι=(g≫V.ι)≫w K
  rw [hV]
  let wComp := originalCobleDVRSecondGlobalWToCentral K (v K) ≫
    originalCobleDVRSecondCentralToGlobal K (v K)
  have hwComp : wComp = w K :=
    originalCobleDVRSecondGlobalWToCentral_over_ambient K (v K)
  have hFactor : ∃ g : Spec (CommRingCat.of (L K r.data.d)) ⟶
      (P.U ⊓ wComp ⁻¹ᵁ (T₁ K)).toScheme,
      g≫(P.U ⊓ wComp ⁻¹ᵁ (T₁ K)).ι=q≫P.U.ι :=
    exists_original_Coble_actual_Ei_cofinal_W_open_factor K (v K) i d t P (T K).val
      (Spec.map (CommRingCat.ofHom (branchPointEval K (a K b i))) (z₀ K)) (D K b i) r (T₁ K) hT
  rw [hwComp] at hFactor
  obtain ⟨g,hg⟩ := hFactor
  have hCommon : r.data.f≫R.ι=q≫P.U.ι≫wComp :=
    original_coble_actual_Ei_cofinal_branch_common_arrow K (v K) i d t P (T K).val
      (Spec.map (CommRingCat.ofHom (branchPointEval K (a K b i))) (z₀ K)) (D K b i) r
  rw [hwComp] at hCommon
  exact ⟨g,hg,hCommon.trans ((Category.assoc q P.U.ι (w K)).symm.trans (congrArg (·≫w K) hg.symm))⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
