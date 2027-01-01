import EPIPaperISexticOriginalCobleDVRActualEulerBranchAmbientOpenArrow
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteAmbientEquations
import EPIPaperISexticOriginalCobleDVRActualEulerBranchRadiusAnyCoeffIso
import EPIActualSpecOpenFactorCoefficient

/-! On the literal original corrected ambient g-open, the two actual
weight equations read as y-a (up to the other nineteen factors) and
z-y² under the very same localized branch Spec arrow.  The section
map is the ordinary restriction/global section map of that arrow,
so it can be used directly for cofinal physical E_i refinement. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualSpecOpenFactorCoefficient
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev B (A : D K) (Q : Q₀ K A) := CommRingCat.of (actualReesChart (I K A) Q.s)
private abbrev L (i : ActualE0BranchIndex) := originalCobleActualEulerBranchLocalRing K i
private abbrev r (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaAFiniteCentralPair K A Q
private abbrev T (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K) (r K A Q)
private abbrev b (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K A) Q.s
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev V₀ := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev a := originalCobleEulerAllBranchParameter K
private abbrev l₀ (i : ActualE0BranchIndex) : ((K[X])[X]) →+* L K i := algebraMap _ _
private abbrev g (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex) :=
  originalCobleDVRActualEulerBranchAmbientOpenArrow K A Q e i

abbrev originalCobleDVRActualEulerBranchAmbientSectionMap
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex) :
    Γ(X K,(T K A Q).val) →+* L K i :=
  ((Scheme.ΓSpecIso (CommRingCat.of (L K i))).hom.hom.comp (g K A Q e i).appTop.hom).comp
    (T K A Q).val.topIso.inv.hom

theorem originalCobleDVRActualEulerBranchAmbientSectionMap_equations
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=originalCobleGammaConormalAChart K) :
    ∃ u w : Γ(X K,(T K A Q).val),
      (J₂ K).ideal (T K A Q)=Ideal.span (Set.singleton u) ∧
      (V₀ K).ideal (T K A Q)=Ideal.span (Set.singleton w) ∧ IsRegular w ∧
      let Φ := originalCobleDVRActualEulerBranchAmbientSectionMap K A Q e i
      let c := l₀ K i (Polynomial.C (originalCobleActualEulerBranchOtherFactors K i))
      IsUnit c ∧
      Φ u=l₀ K i (Polynomial.C Polynomial.X-Polynomial.C (Polynomial.C (a K i)))*c ∧
      Φ w=l₀ K i (Polynomial.X-(Polynomial.C Polynomial.X)^2) := by
  obtain ⟨u,w,hU,hW,hReg,hRead⟩ := originalCobleDVRActualGammaACorrectedGAmbient_actual_equations K A Q
  let k := CommRingCat.ofHom (originalCobleDVRActualEulerBranchAmbientRingMap K A Q e i)
  let _ : IsOpenImmersion (b K A Q) :=
    originalCobleDVRSecondAmbientPairChart_isOpenImmersion K (v K) (Sum.inr (r K A Q,true))
  let hTop : (⊤ : (Spec (B K A Q)).Opens)≤(b K A Q)⁻¹ᵁ (T K A Q).val :=
    (b K A Q).preimage_opensRange.ge
  have hMap (s : Γ(X K,(T K A Q).val)) :
      originalCobleDVRActualEulerBranchAmbientSectionMap K A Q e i s =
        k ((Scheme.ΓSpecIso (B K A Q)).hom ((b K A Q).appLE (T K A Q).val ⊤ hTop s)) :=
    actual_Spec_open_factor_coefficient (T K A Q).val (b K A Q) k (g K A Q e i) hTop
      (originalCobleDVRActualEulerBranchAmbientOpenArrow_native K A Q e i) s
  refine ⟨u,w,hU,hW,hReg,(originalCobleActualEulerBranchLocal_units K i).2,?_,?_⟩
  · exact (hMap u).trans ((congrArg (fun z : B K A Q => k z) (hRead hTop).1).trans
      (originalCobleDVRActualEulerBranchNativeRingMap_radius_of_over_GammaA K A Q e i he))
  · exact (hMap w).trans ((congrArg (fun z : B K A Q => k z) (hRead hTop).2).trans
      (originalCobleDVRActualEulerBranchNativeRingMap_slope K A Q e i))

end EPIPaperISexticProj.E0AlgebraicSpecialization
