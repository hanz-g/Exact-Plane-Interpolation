import EPIPaperISexticOriginalCobleDVRActualEulerBranchNativeFibreArrow
import EPIPaperISexticOriginalCobleDVRSecondActualEulerPolynomialCells
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerLocalCompatibility

/-! The same actual corrected native g-chart map at each original branch
is the restriction of the true canonical global W polynomial cell.
Both genuine ruling arrows agree; uniqueness in the actual global
binary product square proves equality of scheme morphisms.
The ambient actual second-Rees chart equation follows by the original
native exceptional quotient Cartesian square. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A K)
private abbrev C := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev I := (originalCobleDVRSecondCenter K (v K)).ideal (U K)
private abbrev j := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev pz := originalCobleDVRSecondActualEulerProjection K
private abbrev py := originalCobleDVRSecondActualEulerBaseProjection K
private abbrev L (i : ActualE0BranchIndex) := originalCobleActualEulerBranchLocalRing K i
private abbrev ι (i : ActualE0BranchIndex) : ((K[X])[X]) →+* L K i := algebraMap _ _
private abbrev R (i : ActualE0BranchIndex) := Spec.map (CommRingCat.ofHom (ι K i))
private abbrev f (e : C K ≃+* SrcA K) (i : ActualE0BranchIndex) :=
  originalCobleDVRActualEulerBranchNativeArrow K (A K) (Q K) e i
private abbrev c := originalCobleDVRSecondActualEulerPolynomialCell K 1 0

theorem originalCobleDVRActualEulerBranch_cell_factorization
    (e : C K ≃+* SrcA K) (i : ActualE0BranchIndex)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K=originalCobleGammaConormalAChart K) :
    f K e i=R K i≫c K := by
  apply (originalCobleDVRSecondActualEulerBinaryProduct_cartesian K).hom_ext
  · have hY : f K e i≫py K =
        R K i≫Spec.map (CommRingCat.ofHom (Polynomial.C : K[X]→+*(K[X])[X]))≫
          standardBinaryPolynomialChartArrow K 1 := by
      have h := originalCobleDVRActualEulerBranchNativeArrow_y K (A K) (Q K) e i he
      change f K e i≫q K≫(originalCobleStrictTransformIsoSource K).hom=_
      exact h.trans ((congrArg (·≫standardBinaryPolynomialChartArrow K 1)
        (Spec.map_comp (CommRingCat.ofHom (Polynomial.C : K[X]→+*(K[X])[X]))
          (CommRingCat.ofHom (ι K i)))).trans (Category.assoc _ _ _))
    exact hY.trans ((congrArg (R K i≫·)
      (originalCobleDVRSecondActualEulerPolynomialCell_y K 1 0)).symm.trans (Category.assoc _ _ _).symm)
  · let a := originalCobleDVRActualEulerBranchNativePullbackArrow K (A K) (Q K) e i
    have hW : a≫pullback.snd (j K) (q K)=f K e i :=
      originalCobleDVRActualEulerBranchNativePullbackArrow_over_W K (A K) (Q K) e i
    have h₀ := original_Coble_DVR_actual_GammaA_local_Euler_compatibility K (A K) (Q K) (pz K)
      (originalCobleDVRSecondActualEulerProjection_GammaA K)
    have hz := originalCobleDVRActualEulerBranchNativePullbackArrow_z K (A K) (Q K) e i he
    calc
      _ = (a≫pullback.snd (j K) (q K))≫pz K := congrArg (·≫pz K) hW.symm
      _ = a≫pullback.snd (j K) (q K)≫pz K := Category.assoc _ _ _
      _ = _ := (congrArg (a≫·) h₀).trans (hz.trans
        ((congrArg (R K i≫·) (originalCobleDVRSecondActualEulerPolynomialCell_z K 1 0)).symm.trans
          (Category.assoc _ _ _).symm))

theorem originalCobleDVRActualEulerBranch_ambient_g_factorization
    (e : C K ≃+* SrcA K) (i : ActualE0BranchIndex)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K=originalCobleGammaConormalAChart K) :
    Spec.map (CommRingCat.ofHom (originalCobleDVRActualEulerBranchNativeRingMap K (A K) (Q K) e i))≫
      Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient (I K) (Q K).s))≫
        originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K) (Q K).s =
      R K i≫c K≫originalCobleDVRSecondGlobalWToSecond K (v K) := by
  let b := Spec.map (CommRingCat.ofHom (originalCobleDVRActualEulerBranchNativeRingMap K (A K) (Q K) e i))
  let n := nativeExceptionalFibreChart (I K) (Q K).s
  let g := nativeExceptionalFibreToProj (I K)
  let p := originalCobleDVRSecondGlobalReesChart K (v K) (U K)
  let N := originalCobleDVRSecondNativeExceptionalToGlobalW K (v K) (U K)
  let w := originalCobleDVRSecondGlobalWToSecond K (v K)
  let C := Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient (I K) (Q K).s))
  let A₀ := ambientNativeChartArrow (I K) (Q K).s
  have h₀ : n≫g=C≫A₀ := nativeExceptionalFibreChart_proj (I K) (Q K).s
  have h₁ : g≫p=N≫w := (originalCobleDVRSecondNativeExceptionalToGlobalW_cartesian K (v K) (U K)).w
  change b≫C≫A₀≫p=R K i≫c K≫w
  calc
    _ = b≫(C≫A₀)≫p := congrArg (b≫·) (Category.assoc C A₀ p).symm
    _ = b≫(n≫g)≫p := congrArg (fun t => b≫t≫p) h₀.symm
    _ = b≫n≫g≫p := by simp only [Category.assoc]
    _ = b≫n≫N≫w := congrArg (fun t => b≫n≫t) h₁
    _ = (f K e i)≫w := by
      change b≫n≫N≫w=(b≫n≫N)≫w
      simp only [Category.assoc]
    _ = (R K i≫c K)≫w := congrArg (·≫w) (originalCobleDVRActualEulerBranch_cell_factorization K e i he)
    _ = _ := Category.assoc _ _ _

end EPIPaperISexticProj.E0AlgebraicSpecialization
