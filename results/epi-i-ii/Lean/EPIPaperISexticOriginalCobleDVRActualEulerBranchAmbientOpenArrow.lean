import EPIPaperISexticOriginalCobleDVRActualEulerBranchNativeBaseArrow
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteCentralPair
import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientPrincipalAtlas

/-! The physical corrected g chart of the actual total family: the
same localized branch map to W factors through this native ambient
open, with no new choice of affine or weighted generators. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev B (A : D K) (Q : Q₀ K A) := actualReesChart (I K A) Q.s
private abbrev L (i : ActualE0BranchIndex) := originalCobleActualEulerBranchLocalRing K i
private abbrev r (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaAFiniteCentralPair K A Q
private abbrev T (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K) (r K A Q)
private abbrev b (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K A) Q.s

abbrev originalCobleDVRActualEulerBranchAmbientRingMap
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex) :
    B K A Q →+* L K i :=
  (originalCobleDVRActualEulerBranchNativeRingMap K A Q e i).comp
    (nativeExceptionalChartQuotient (I K A) Q.s)

local instance actual_corrected_g_open (A : D K) (Q : Q₀ K A) : IsOpenImmersion (b K A Q) :=
  originalCobleDVRSecondAmbientPairChart_isOpenImmersion K (v K) (Sum.inr (r K A Q,true))

private theorem native_g_range_subset (A : D K) (Q : Q₀ K A) :
    Set.range (b K A Q) ⊆ Set.range (T K A Q).val.ι := by
  have hRange : (b K A Q).opensRange=(T K A Q).val := rfl
  intro x hx
  rw [Scheme.Opens.range_ι,←hRange]
  exact Scheme.Hom.mem_opensRange.mpr hx

def originalCobleDVRActualEulerBranchAmbientOpenArrow
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex) :
    Spec (CommRingCat.of (L K i)) ⟶ (T K A Q).val.toScheme :=
  Spec.map (CommRingCat.ofHom (originalCobleDVRActualEulerBranchAmbientRingMap K A Q e i))≫
    IsOpenImmersion.lift (T K A Q).val.ι (b K A Q) (native_g_range_subset K A Q)

theorem originalCobleDVRActualEulerBranchAmbientOpenArrow_native
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex) :
    originalCobleDVRActualEulerBranchAmbientOpenArrow K A Q e i≫(T K A Q).val.ι =
      Spec.map (CommRingCat.ofHom (originalCobleDVRActualEulerBranchAmbientRingMap K A Q e i))≫b K A Q := by
  unfold originalCobleDVRActualEulerBranchAmbientOpenArrow
  exact (Category.assoc _ _ _).trans
    (congrArg (Spec.map (CommRingCat.ofHom (originalCobleDVRActualEulerBranchAmbientRingMap K A Q e i))≫·)
      (IsOpenImmersion.lift_fac (T K A Q).val.ι (b K A Q) (native_g_range_subset K A Q)))

theorem originalCobleDVRActualEulerBranchAmbientOpenArrow_over_W
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex) :
    originalCobleDVRActualEulerBranchAmbientOpenArrow K A Q e i≫(T K A Q).val.ι =
      originalCobleDVRActualEulerBranchNativeArrow K A Q e i≫
        (originalCobleDVRSecondGlobalWToCentral K (v K)≫originalCobleDVRSecondCentralToGlobal K (v K)) := by
  let φ := CommRingCat.ofHom (originalCobleDVRActualEulerBranchNativeRingMap K A Q e i)
  let k := CommRingCat.ofHom (nativeExceptionalChartQuotient (I K A) Q.s)
  let a := ambientNativeChartArrow (I K A) Q.s
  let c := nativeExceptionalFibreChart (I K A) Q.s
  let p := nativeExceptionalFibreToProj (I K A)
  let n := originalCobleDVRSecondNativeExceptionalToGlobalW K (v K) (U K A)
  let h := originalCobleDVRSecondGlobalReesChart K (v K) (U K A)
  let w := originalCobleDVRSecondGlobalWToSecond K (v K)
  have hW : p≫h=n≫w := (originalCobleDVRSecondNativeExceptionalToGlobalW_cartesian K (v K) (U K A)).w
  have hNative : c≫p=Spec.map k≫a := nativeExceptionalFibreChart_proj (I K A) Q.s
  calc
    _ = Spec.map (k≫φ)≫b K A Q :=
      originalCobleDVRActualEulerBranchAmbientOpenArrow_native K A Q e i
    _ = Spec.map φ≫(Spec.map k≫a)≫h := by
      change Spec.map (k≫φ)≫(a≫h)=_
      exact (congrArg (·≫(a≫h)) (Spec.map_comp k φ)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (Spec.map φ≫·) (Category.assoc _ _ _).symm))
    _ = Spec.map φ≫(c≫p)≫h := congrArg (fun z => Spec.map φ≫z≫h) hNative.symm
    _ = Spec.map φ≫c≫(p≫h) := by simp only [Category.assoc]
    _ = Spec.map φ≫c≫(n≫w) := congrArg (fun z => Spec.map φ≫c≫z) hW
    _ = originalCobleDVRActualEulerBranchNativeArrow K A Q e i≫w := by
      change Spec.map φ≫c≫(n≫w)=(Spec.map φ≫(c≫n))≫w
      simp only [Category.assoc]
    _ = _ := congrArg (originalCobleDVRActualEulerBranchNativeArrow K A Q e i≫·)
      (originalCobleDVRSecondGlobalWToCentral_over_ambient K (v K)).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
