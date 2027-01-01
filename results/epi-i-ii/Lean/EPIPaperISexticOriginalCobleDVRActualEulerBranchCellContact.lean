import EPIPaperISexticOriginalCobleDVRActualEulerBranchCellComparison
import EPIPaperISexticOriginalCobleDVRActualEulerBranchAmbientContact
import EPIPaperISexticOriginalCobleActualEulerBranchPolynomialPointArrow

/-! Actual common branch arrow for the literal global W polynomial
cell at the same corrected g opening. The ordinary polynomial
field point is the original labelled old E_i contact in the total
scheme. This is the geometric input of the weighted cofinal lemma. -/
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
private abbrev j := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A K) (Q K))
private abbrev L (i : ActualE0BranchIndex) := originalCobleActualEulerBranchLocalRing K i
private abbrev R (i : ActualE0BranchIndex) := Spec.map
  (CommRingCat.ofHom (algebraMap ((K[X])[X]) (L K i)))
private abbrev c := originalCobleDVRSecondActualEulerPolynomialCell K 1 0
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)≫originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev g (e : C K ≃+* SrcA K) (i : ActualE0BranchIndex) :=
  originalCobleDVRActualEulerBranchAmbientOpenArrow K (A K) (Q K) e i
private abbrev i (b : Bool) (k : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder k)
private abbrev p (b : Bool) (k : Fin 10) := originalCobleGammaAOrderedContactToExceptional K (i b k)
private abbrev f (k : Fin 10) := pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder k))≫
    originalCobleDVRSecondActualOldAmbientInclusion K (v K)

theorem originalCobleDVRActualEulerBranchAmbientOpenArrow_over_cell
    (e : C K ≃+* SrcA K) (i : ActualE0BranchIndex)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K=originalCobleGammaConormalAChart K) :
    g K e i≫(T K).val.ι=R K i≫(c K≫w K) := by
  exact (originalCobleDVRActualEulerBranchAmbientOpenArrow_over_W K (A K) (Q K) e i).trans
    ((congrArg (·≫w K) (originalCobleDVRActualEulerBranch_cell_factorization K e i he)).trans
      (Category.assoc _ _ _))

theorem originalCobleDVRActualEulerBranchPolynomialPoint_over_old_contact
    (e : C K ≃+* SrcA K) (b : Bool) (k : Fin 10)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K=originalCobleGammaConormalAChart K) :
    originalCobleActualEulerBranchPolynomialPointArrow K (i b k)≫(c K≫w K)=p K b k≫f K k := by
  let ℓ := Spec.map (CommRingCat.ofHom (originalCobleActualEulerBranchPointRead K (i b k)))
  have hP : ℓ≫R K (i b k)=originalCobleActualEulerBranchPolynomialPointArrow K (i b k) :=
    originalCobleActualEulerBranchPolynomialPointArrow_localized K (i b k)
  have hg := originalCobleDVRActualEulerBranchAmbientOpenArrow_over_cell K e (i b k) he
  calc
    _ = (ℓ≫R K (i b k))≫(c K≫w K) := congrArg (·≫c K≫w K) hP.symm
    _ = ℓ≫R K (i b k)≫(c K≫w K) := Category.assoc _ _ _
    _ = ℓ≫g K e (i b k)≫(T K).val.ι := congrArg (ℓ≫·) hg.symm
    _ = _ := originalCobleDVRActualEulerBranchAmbientPoint_over_old_contact K (A K) (Q K) e (i b k) he

end EPIPaperISexticProj.E0AlgebraicSpecialization
