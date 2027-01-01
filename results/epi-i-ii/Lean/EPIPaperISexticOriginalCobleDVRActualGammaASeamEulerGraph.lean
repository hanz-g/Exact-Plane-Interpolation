import EPISharedSpecMap
import EPIPaperISexticOriginalCobleDVRActualGammaASeamShear
import EPIPaperISexticOriginalCobleDVRActualEulerBranchSeamPoint
import EPIPaperISexticOriginalCobleDVRSecondWLocalFiniteEulerPolynomialArrow

/-! The true original Γ_A closed seam has exactly the finite z=y²
arrow whenever the global Euler ruling has the already constructed
local restriction. No assumption about the old seam is made. -/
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
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev δ (A : D K) := originalCobleDVRActualGammaAFiniteEulerDelta K A
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev s := originalCobleDVRSecondCentralGammaToW K (v K)
private abbrev M {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) := Spec.map (CommRingCat.ofHom f)
/-- On a chart where the seam is the zero section, the ruling is read by
the polynomial shear followed by the coefficient map of that chart. -/
theorem gammaA_localEuler_graph (w : Fin 10 → K × K)
    (V : (originalCobleDVRFirstGlued K w).affineOpens)
    (t r : actualReesIndex ((originalCobleDVRSecondCenter K w).ideal V))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K w V t r)
    (d : OriginalCobleDVRSecondCentreAffineRing K w V)
    (e : OriginalCobleDVRSecondCentreAffineRing K w V ≃+* SrcA K)
    (he : M e.toRingHom ≫ originalCobleDVRSecondCenterAffineChart K w V = originalCobleGammaConormalAChart K)
    (read : K[X] →+* SrcA K)
    (hread : let _ := (originalCobleDVRSecondCentreActualKRing K w V).toAlgebra
      (e.toRingHom.comp Polynomial.constantCoeff).comp
        (standardBinaryFiniteEulerPolynomialMap K _ d) = read)
    (hs : originalCobleDVRSecondCenterAffineChart K w V ≫ originalCobleDVRSecondCentralGammaToW K w =
      M (Polynomial.constantCoeff.comp R.e₁.toRingHom) ≫ originalCobleDVRSecondGlobalWNativeChart K w V r)
    (p : OriginalCobleDVRSecondGlobalExceptionalOverGamma K w ⟶ standardBinaryProj K)
    (hp : pullback.snd (originalCobleDVRSecondCenterAffineChart K w V)
      (originalCobleDVRSecondGlobalWToGamma K w) ≫ p =
        originalCobleDVRSecondW_localEulerProjection K w V t r R d) :
    originalCobleGammaConormalAChart K ≫ originalCobleDVRSecondCentralGammaToW K w ≫ p =
      M read ≫ standardBinaryPolynomialChartArrow K 0 := by
  let _ := (originalCobleDVRSecondCentreActualKRing K w V).toAlgebra
  let α := Polynomial.constantCoeff.comp R.e₁.toRingHom
  let E := R.e₁.symm.toRingHom
  let f := standardBinaryFiniteEulerPolynomialMap K _ d
  let n := nativeExceptionalFibreChart ((originalCobleDVRSecondCenter K w).ideal V) r
  let H := originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K w V
  have hα : (e.toRingHom.comp α).comp E = e.toRingHom.comp Polynomial.constantCoeff := by
    apply RingHom.ext
    intro z
    exact congrArg (fun u => e (Polynomial.constantCoeff u)) (R.e₁.apply_symm_apply z)
  have hN := originalCobleDVRSecondW_localEuler_corrected_g_polynomial_arrow K w V t r R d
  have hS := hs.trans (congrArg (fun z => M α ≫ n ≫ z) H.isoPullback_hom_snd.symm)
  rw [← he, Category.assoc, ← Category.assoc _ (originalCobleDVRSecondCentralGammaToW K w),
    hS, Category.assoc, Category.assoc, Category.assoc, hp, ← Category.assoc n, ← Category.assoc]
  simp only [Category.assoc] at hN ⊢
  rw [hN]
  simp only [← Category.assoc, M, EPI.Shared.specMap_comp]
  exact congrArg (fun z => M z ≫ standardBinaryPolynomialChartArrow K 0)
    ((congrArg (fun z => z.comp f) hα).trans hread)

theorem originalCobleDVRActualGammaASeamEulerGraph_of_local_ruling
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K)
    (he : M e.toRingHom≫j K A=originalCobleGammaConormalAChart K)
    (p_z : OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K) ⟶ standardBinaryProj K)
    (hp : pullback.snd (j K A) (q K)≫p_z =
      originalCobleDVRSecondW_localEulerProjection K (v K) (U K A) Q.t Q.s Q.R (δ K A)) :
    originalCobleGammaConormalAChart K≫s K≫p_z =
      M (originalCobleGammaAFiniteEulerSquareRead K)≫standardBinaryPolynomialChartArrow K 0 := by
  exact gammaA_localEuler_graph K (v K) (U K A) Q.t Q.s Q.R (δ K A) e he
    (originalCobleGammaAFiniteEulerSquareRead K)
    (originalCobleDVRActualGammaASeamShear_exact K A e he)
    (originalCobleDVRActualGammaAFiniteEulerOrdered_seam K A Q) p_z hp

end EPIPaperISexticProj.E0AlgebraicSpecialization
