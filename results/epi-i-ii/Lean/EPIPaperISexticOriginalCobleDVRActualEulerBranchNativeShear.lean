import EPIPaperISexticOriginalCobleDVRActualEulerBranchNativeMap
import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCoeffScalar
import EPIPaperICobleStandardBinaryFiniteEulerPolynomialEval

/-! On the *same* actual corrected g-chart quotient map Φ, its
composition with the actual finite Euler shear is precisely the
outer z injection followed by localization at the genuine branch d.
The scalar and square coefficient are proved on the original center. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev κ (A : D K) := originalCobleDVRSecondCentreActualKRing K (v K) (U K A)
private abbrev L (i : ActualE0BranchIndex) := originalCobleActualEulerBranchLocalRing K i
private abbrev ι (i : ActualE0BranchIndex) : ((K[X])[X]) →+* L K i := algebraMap _ _
private abbrev y : (K[X])[X] := Polynomial.C Polynomial.X
private abbrev z : (K[X])[X] := Polynomial.X

theorem originalCobleDVRActualEulerBranchNativeShear_exact
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=originalCobleGammaConormalAChart K) :
    let _ : Algebra K (C K A) := (κ K A).toAlgebra
    ((originalCobleDVRActualEulerBranchNativeRingMap K A Q e i).comp Q.R.e₁.symm.toRingHom).comp
      (standardBinaryFiniteEulerPolynomialMap K (C K A) (originalCobleDVRActualGammaAFiniteEulerDelta K A)) =
        (ι K i).comp (Polynomial.mapRingHom (Polynomial.C : K →+* K[X])) := by
  let _ : Algebra K (C K A) := (κ K A).toAlgebra
  let ε := originalCobleActualEulerBranchBaseMap K i
  let f := ε.comp e.toRingHom
  let δ := originalCobleDVRActualGammaAFiniteEulerDelta K A
  let g := Polynomial.eval₂RingHom f (ι K i (z K-(y K)^2))
  let H := standardBinaryFiniteEulerPolynomialMap K (C K A) δ
  let Φ := originalCobleDVRActualEulerBranchNativeRingMap K A Q e i
  have hΦ : Φ.comp Q.R.e₁.symm.toRingHom=g := by
    apply RingHom.ext
    intro x
    change g (Q.R.e₁ (Q.R.e₁.symm x))=g x
    exact congrArg g (Q.R.e₁.apply_symm_apply x)
  have hκ (c : K) : f (κ K A c)=ι K i (Polynomial.C (Polynomial.C c)) := by
    have hc : actualAChartXZPolynomial K (Polynomial.C c)=algebraMap K (SrcA K) c :=
      (actualAChartXZPolynomial K).commutes c
    change ε (e (κ K A c))=_
    exact (congrArg ε (originalCobleDVRActualGammaAFrameCoeff_actual_scalar K A e he c)).trans
      ((congrArg ε hc).symm.trans (originalCobleActualEulerBranchBaseMap_polynomial K i (Polynomial.C c)))
  have hδ : f δ=ι K i ((y K)^2) := by
    change ε (e δ)=_
    exact (congrArg ε (originalCobleDVRActualGammaAFrameCoeff_actual_delta K A e he)).trans
      ((map_pow ε _ _).trans ((congrArg (fun z : L K i => z^2)
        (originalCobleActualEulerBranchBaseMap_y K i)).trans (map_pow (ι K i) _ _).symm))
  change (Φ.comp Q.R.e₁.symm.toRingHom).comp H=_
  exact (congrArg (fun k : (C K A)[X] →+* L K i => k.comp H) hΦ).trans
    (standardBinaryFiniteEulerPolynomialMap_eval_shear K (C K A) (L K i) f (ι K i) δ hκ hδ)

end EPIPaperISexticProj.E0AlgebraicSpecialization
