import EPIPaperISexticOriginalCobleDVRActualEulerBranchNativeShear
import EPIPaperISexticOriginalCobleDVRActualEulerBranchNativeBaseArrow
import EPIPaperISexticOriginalCobleDVRSecondWLocalFiniteEulerPolynomialArrow

/-! The same φ-induced branch arrow into the actual W|U has the true
outer z projection on the local finite Euler ruling. Its projection to
global W is the exact branch native arrow already used for y. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev κ (A : D K) := originalCobleDVRSecondCentreActualKRing K (v K) (U K A)
private abbrev L (i : ActualE0BranchIndex) := originalCobleActualEulerBranchLocalRing K i
private abbrev ι (i : ActualE0BranchIndex) : ((K[X])[X]) →+* L K i := algebraMap _ _
private abbrev r₁ : K[X]→+*(K[X])[X] := Polynomial.mapRingHom (Polynomial.C : K →+* K[X])
private abbrev δ (A : D K) := originalCobleDVRActualGammaAFiniteEulerDelta K A
private abbrev p (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondW_localEulerProjection K (v K) (U K A) Q.t Q.s Q.R (δ K A)

def originalCobleDVRActualEulerBranchNativePullbackArrow
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex) :
    Spec (CommRingCat.of (L K i)) ⟶ pullback (j K A) (q K) :=
  Spec.map (CommRingCat.ofHom (originalCobleDVRActualEulerBranchNativeRingMap K A Q e i))≫
    nativeExceptionalFibreChart (I K A) Q.s≫
      (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K (v K) (U K A)).isoPullback.hom

theorem originalCobleDVRActualEulerBranchNativePullbackArrow_over_W
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex) :
    originalCobleDVRActualEulerBranchNativePullbackArrow K A Q e i≫pullback.snd (j K A) (q K) =
      originalCobleDVRActualEulerBranchNativeArrow K A Q e i := by
  let f := Spec.map (CommRingCat.ofHom (originalCobleDVRActualEulerBranchNativeRingMap K A Q e i))
  let c := nativeExceptionalFibreChart (I K A) Q.s
  let H := originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K (v K) (U K A)
  change (f≫c≫H.isoPullback.hom)≫pullback.snd (j K A) (q K)=
    f≫c≫originalCobleDVRSecondNativeExceptionalToGlobalW K (v K) (U K A)
  simp only [Category.assoc,H.isoPullback_hom_snd]

theorem originalCobleDVRActualEulerBranchNativePullbackArrow_z
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=originalCobleGammaConormalAChart K) :
    originalCobleDVRActualEulerBranchNativePullbackArrow K A Q e i≫p K A Q=
      Spec.map (CommRingCat.ofHom (ι K i))≫Spec.map (CommRingCat.ofHom (r₁ K))≫
        standardBinaryPolynomialChartArrow K 0 := by
  let _ : Algebra K (C K A) := (κ K A).toAlgebra
  let f := CommRingCat.ofHom (originalCobleDVRActualEulerBranchNativeRingMap K A Q e i)
  let g := CommRingCat.ofHom Q.R.e₁.symm.toRingHom
  let h := CommRingCat.ofHom (standardBinaryFiniteEulerPolynomialMap K (C K A) (δ K A))
  let l := CommRingCat.ofHom (ι K i)
  let r := CommRingCat.ofHom (r₁ K)
  let c := nativeExceptionalFibreChart (I K A) Q.s
  let H := originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K (v K) (U K A)
  let b := standardBinaryPolynomialChartArrow K 0
  have hR : h≫g≫f=r≫l := by
    apply CommRingCat.hom_ext
    exact originalCobleDVRActualEulerBranchNativeShear_exact K A Q e i he
  have hZ : c≫H.isoPullback.hom≫p K A Q=Spec.map g≫Spec.map h≫b :=
    originalCobleDVRSecondW_localEuler_corrected_g_polynomial_arrow K (v K) (U K A) Q.t Q.s Q.R (δ K A)
  change (Spec.map f≫c≫H.isoPullback.hom)≫p K A Q=Spec.map l≫Spec.map r≫b
  calc
    _ = Spec.map f≫(c≫H.isoPullback.hom≫p K A Q) := by simp only [Category.assoc]
    _ = Spec.map f≫Spec.map g≫Spec.map h≫b := congrArg (Spec.map f≫·) hZ
    _ = Spec.map (h≫g≫f)≫b := by simp only [Spec.map_comp,Category.assoc]
    _ = Spec.map (r≫l)≫b := congrArg (fun w => Spec.map w≫b) hR
    _ = _ := by simp only [Spec.map_comp,Category.assoc]

end EPIPaperISexticProj.E0AlgebraicSpecialization
