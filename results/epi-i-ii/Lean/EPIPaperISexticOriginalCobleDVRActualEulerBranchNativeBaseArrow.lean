import EPIPaperISexticOriginalCobleDVRActualEulerBranchNativeMap
import EPIPaperISexticOriginalCobleActualEulerBranchBaseArrow
import EPIPaperISexticOriginalCobleDVRSecondGlobalWNativeChartRestriction

/-! The actual restricted branch scheme arrow, obtained by Spec of the
actual corrected g-chart quotient map, has the true y projection to the
original normalization. This is an exact geometric, not an algebra-only,
comparison of the same local map. -/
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
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev R (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev L (i : ActualE0BranchIndex) := originalCobleActualEulerBranchLocalRing K i
private abbrev eΓ := originalCobleStrictTransformIsoSource K
private abbrev p (i : ActualE0BranchIndex) : K[X] →+* L K i :=
  (algebraMap ((K[X])[X]) (L K i)).comp Polynomial.C

def originalCobleDVRActualEulerBranchNativeArrow
    (A : D K) (Q : Q₀ K A) (e : R K A ≃+* SrcA K) (i : ActualE0BranchIndex) :
    Spec (CommRingCat.of (L K i)) ⟶ OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K) :=
  Spec.map (CommRingCat.ofHom (originalCobleDVRActualEulerBranchNativeRingMap K A Q e i))≫
    originalCobleDVRSecondGlobalWNativeChart K (v K) (U K A) Q.s

theorem originalCobleDVRActualEulerBranchNativeArrow_y
    (A : D K) (Q : Q₀ K A) (e : R K A ≃+* SrcA K) (i : ActualE0BranchIndex)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=originalCobleGammaConormalAChart K) :
    originalCobleDVRActualEulerBranchNativeArrow K A Q e i≫
      originalCobleDVRSecondGlobalWToGamma K (v K)≫(eΓ K).hom =
        Spec.map (CommRingCat.ofHom (p K i))≫standardBinaryPolynomialChartArrow K 1 := by
  let x := originalCobleDVRSecondGlobalWNativeChart K (v K) (U K A) Q.s
  let q := originalCobleDVRSecondGlobalWToGamma K (v K)
  let n := originalCobleDVRSecondNativeExceptionalToGlobalW K (v K) (U K A)
  let c := nativeExceptionalFibreChart (I K A) Q.s
  let C := nativeExceptionalFibreToCentre (I K A)
  let b := CommRingCat.ofHom (nativeExceptionalChartBase (I K A) Q.s)
  let φ := CommRingCat.ofHom (originalCobleDVRActualEulerBranchNativeRingMap K A Q e i)
  let ζ := CommRingCat.ofHom (originalCobleActualEulerBranchBaseMap K i)
  let ε := CommRingCat.ofHom e.toRingHom
  have hx : x≫q=Spec.map b≫j K A := by
    change (c≫n)≫q=_
    calc
      _ = c≫n≫q := Category.assoc _ _ _
      _ = c≫C≫j K A := congrArg (c≫·)
        (originalCobleDVRSecondNativeExceptionalToGlobalW_over_Gamma K (v K) (U K A))
      _ = (c≫C)≫j K A := (Category.assoc _ _ _).symm
      _ = _ := congrArg (·≫j K A) (nativeExceptionalFibreChart_centre (I K A) Q.s)
  have hφ : b≫φ=ε≫ζ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact originalCobleDVRActualEulerBranchNativeRingMap_base K A Q e i
  change (Spec.map φ≫x)≫q≫(eΓ K).hom=_
  calc
    _ = Spec.map φ≫(x≫q)≫(eΓ K).hom := by simp only [Category.assoc]
    _ = Spec.map φ≫(Spec.map b≫j K A)≫(eΓ K).hom :=
      congrArg (fun w => Spec.map φ≫w≫(eΓ K).hom) hx
    _ = Spec.map (b≫φ)≫j K A≫(eΓ K).hom := by rw [Spec.map_comp];simp only [Category.assoc]
    _ = Spec.map (ε≫ζ)≫j K A≫(eΓ K).hom := congrArg (fun w => Spec.map w≫j K A≫(eΓ K).hom) hφ
    _ = Spec.map ζ≫(Spec.map ε≫j K A)≫(eΓ K).hom := by rw [Spec.map_comp];simp only [Category.assoc]
    _ = Spec.map ζ≫originalCobleGammaConormalAChart K≫(eΓ K).hom :=
      congrArg (fun w => Spec.map ζ≫w≫(eΓ K).hom) he
    _ = _ := originalCobleActualEulerBranchBaseArrow_over_binary K i

end EPIPaperISexticProj.E0AlgebraicSpecialization
