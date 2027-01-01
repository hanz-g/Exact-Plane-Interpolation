import EPIPaperISexticOriginalCobleDVRSecondActualEulerPrescribedContact
import EPIPaperISexticOriginalCobleDVRSecondEiCofinalWOpenFactor

/-! Same actual prescribed contact geometry on variable P₀ and
    arbitrary genuine ambient native open U₁. On the *given* common
    W open V₁, produce one actual localization arrow g with both
    literal affine and ambient equalities, the full marked field
    morphism equality (not just its image point), and the nonzero
    denominator of this very r. No fixed G, cubic or Hom scalar. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualAffinePolynomialCommonRefinement EPI.ActualNativeLaurentChartReadback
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
private abbrev C₀ := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev j := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev i (b : Bool) (k : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder k)
private abbrev a := originalCobleEulerAllBranchParameter K
private abbrev D (b : Bool) (k : Fin 10) := originalCobleActualEulerBranchDenominator K (i b k)
private abbrev z : Spec (CommRingCat.of K) := ⟨⊥,Ideal.isPrime_bot⟩
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K (v K) d t
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev w := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev f (k : Fin 10) := originalCobleActualEiToSecond K (v K) k
private abbrev pt (b : Bool) (k : Fin 10) := originalCobleGammaAOrderedContactToExceptional K (i b k)
private abbrev H := WChartRing K
private abbrev L (D : H K) := Localization.Away D


theorem exists_original_coble_actual_Euler_prescribed_contact_same_native_common_open_and_field_arrow
    (d t : ℕ) (P₀ : P K d t)
    (hP : P₀.affine.inv≫P₀.U.ι=originalCobleDVRSecondActualEulerPolynomialCell K 1 0)
    (e : C₀ K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K=originalCobleGammaConormalAChart K)
    (b : Bool) (k : Fin 10)
    (r : originalCobleActualEulerPrescribedContactRefinement K d t P₀ b k)
    (U₁ : (S₂ K).Opens) (hU : r.r.chart.A.val≤U₁)
    (V₁ : (W K).Opens) (hInter : V₁=P₀.U ⊓ (w K)⁻¹ᵁ U₁) :
    ∃ g : Spec (CommRingCat.of (L K r.data.d)) ⟶ V₁.toScheme,
      g≫V₁.ι=(Spec.map (CommRingCat.ofHom (algebraMap (H K) (L K r.data.d)))≫P₀.affine.inv)≫P₀.U.ι ∧
      r.data.f≫r.r.chart.A.val.ι=(g≫V₁.ι)≫w K ∧
      Spec.map (CommRingCat.ofHom (branchPointEval K (a K (i b k))))≫
        originalCobleActualWPolynomialFullToSecond K (v K) d t P₀=pt K b k≫f K k ∧
      branchPointEval K (a K (i b k)) r.data.d≠0 := by
  subst V₁
  let q := originalCobleWPolynomialCommonRefinementArrow K r.data.d P₀.affine
  let wComp := originalCobleDVRSecondGlobalWToCentral K (v K)≫originalCobleDVRSecondCentralToGlobal K (v K)
  have hwComp : wComp=w K := originalCobleDVRSecondGlobalWToCentral_over_ambient K (v K)
  have hFactor : ∃ g : Spec (CommRingCat.of (L K r.data.d)) ⟶ (P₀.U ⊓ wComp⁻¹ᵁ U₁).toScheme,
      g≫(P₀.U ⊓ wComp⁻¹ᵁ U₁).ι=q≫P₀.U.ι :=
    exists_original_Coble_actual_Ei_cofinal_W_open_factor K (v K) k d t P₀ (T K).val
      (Spec.map (CommRingCat.ofHom (branchPointEval K (a K (i b k)))) (z K)) (D K b k) r U₁ hU
  rw [hwComp] at hFactor
  obtain ⟨g,hg⟩ := hFactor
  have hCommon : r.data.f≫r.r.chart.A.val.ι=q≫P₀.U.ι≫wComp :=
    original_coble_actual_Ei_cofinal_branch_common_arrow K (v K) k d t P₀ (T K).val
      (Spec.map (CommRingCat.ofHom (branchPointEval K (a K (i b k)))) (z K)) (D K b k) r
  rw [hwComp] at hCommon
  have hPt : Spec.map (CommRingCat.ofHom (branchPointEval K (a K (i b k))))≫
      originalCobleActualWPolynomialFullToSecond K (v K) d t P₀=pt K b k≫f K k :=
    (congrArg (Spec.map (CommRingCat.ofHom (branchPointEval K (a K (i b k))))≫·)
      (original_coble_actual_Euler_framed_finite_chart_full_arrow K d t P₀ hP)).trans
      (originalCobleDVRActualEulerBranchPolynomialPoint_over_old_contact K e b k he)
  have hD : branchPointEval K (a K (i b k)) r.data.d≠0 :=
    (original_coble_branch_field_point_mem_basicOpen_iff K (a K (i b k)) (z K) r.data.d).mp r.data.contains
  exact ⟨g,hg,hCommon.trans ((Category.assoc q P₀.U.ι (w K)).symm.trans (congrArg (·≫w K) hg.symm)),hPt,hD⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
