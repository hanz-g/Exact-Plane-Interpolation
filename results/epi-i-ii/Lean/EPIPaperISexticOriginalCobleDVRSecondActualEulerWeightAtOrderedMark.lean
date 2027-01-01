import EPIPaperISexticOriginalCobleDVRSecondActualExtendingWBranchWeight
import EPIPaperISexticOriginalCobleDVRActualEulerBranchCellContact
import EPIPaperISexticOriginalCobleDVRActualEulerBranchAmbientSectionReadback
import EPIPaperISexticOriginalCobleDVRActualEulerBranchAmbientContactMembership

/-! Actual finite Euler polynomial chart of the original W, one
literal ordered old exceptional contact at a time. This binds the
already proved cofinal weighted transfer to the actual branch point,
actual ambient corrected g-open and its two exact weight equations. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open Scheme.IdealSheafData EPI.ActualAffinePolynomialCommonRefinement
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A K)
private abbrev C := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev j := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A K) (Q K))
private abbrev i (b : Bool) (k : Fin 10) : ActualE0BranchIndex :=
  (b,originalCobleFinTenOrder k)
private abbrev a := originalCobleEulerAllBranchParameter K
private abbrev D (b : Bool) (k : Fin 10) := originalCobleActualEulerBranchDenominator K (i b k)
private abbrev L (b : Bool) (k : Fin 10) := originalCobleActualEulerBranchLocalRing K (i b k)
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K) ≫
  originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K (v K) d t
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))

theorem original_coble_actual_Euler_framed_finite_chart_full_arrow
    (d t : ℕ) (P₀ : P K d t)
    (hP : P₀.affine.inv ≫ P₀.U.ι = originalCobleDVRSecondActualEulerPolynomialCell K 1 0) :
    originalCobleActualWPolynomialFullToSecond K (v K) d t P₀ =
      originalCobleDVRSecondActualEulerPolynomialCell K 1 0 ≫ w K := by
  unfold originalCobleActualWPolynomialFullToSecond
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ w K) hP)

theorem original_coble_actual_Euler_framed_finite_chart_at_ordered_mark
    (d t : ℕ) (P₀ : P K d t)
    (hP : P₀.affine.inv ≫ P₀.U.ι = originalCobleDVRSecondActualEulerPolynomialCell K 1 0)
    (e : C K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K = originalCobleGammaConormalAChart K)
    (b : Bool) (k : Fin 10)
    (m : originalCobleDVRSecondExtendingSource K (v K) t ⟶
      originalCobleDVRSecondExtendingTarget K (v K) d (d/6)) :
    (branchParameter K)^t ∣ branchSeriesMap K (a K (i b k))
      (originalCobleActualWPolynomialReadback K (v K) d t P₀ ((AW K).map m)) := by
  let z : Spec (CommRingCat.of K) := ⟨⊥,Ideal.isPrime_bot⟩
  let y := originalCobleGammaAOrderedContactToExceptional K (i b k) z
  let g := originalCobleDVRActualEulerBranchAmbientOpenArrow K (A K) (Q K) e (i b k)
  let c : Spec (CommRingCat.of (WChartRing K)) ⟶ S₂ K :=
    originalCobleDVRSecondActualEulerPolynomialCell K 1 0 ≫ w K
  have hFull : originalCobleActualWPolynomialFullToSecond K (v K) d t P₀ = c :=
    original_coble_actual_Euler_framed_finite_chart_full_arrow K d t P₀ hP
  have hPt : Spec.map (CommRingCat.ofHom (branchPointEval K (a K (i b k)))) ≫ c =
      originalCobleGammaAOrderedContactToExceptional K (i b k) ≫ originalCobleActualEiToSecond K (v K) k :=
    originalCobleDVRActualEulerBranchPolynomialPoint_over_old_contact K e b k he
  have hx : originalCobleActualWPolynomialFullToSecond K (v K) d t P₀
      (Spec.map (CommRingCat.ofHom (branchPointEval K (a K (i b k)))) z) =
      originalCobleActualEiToSecond K (v K) k y := by
    rw [hFull]
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      ((congrArg (fun f => f z) hPt).trans (Scheme.Hom.comp_apply _ _ _))
  have hy : originalCobleActualEiToSecond K (v K) k y ∈ (T K).val :=
    originalCobleDVRActualEulerBranchAmbientContact_mem_corrected_open K (A K) (Q K) e b k he z
  have hD : branchPointEval K (a K (i b k)) (D K b k) ≠ 0 :=
    originalCobleActualEulerBranchDenominator_at_branch_ne_zero K (i b k)
  have hg : g ≫ (T K).val.ι = localizationArrow (D K b k) ≫
      originalCobleActualWPolynomialFullToSecond K (v K) d t P₀ :=
    (originalCobleDVRActualEulerBranchAmbientOpenArrow_over_cell K e (i b k) he).trans
      (congrArg (localizationArrow (D K b k) ≫ ·) hFull.symm)
  obtain ⟨u₀,v₀,hJ,hV,_,hUnit,hR,hS⟩ :=
    originalCobleDVRActualEulerBranchAmbientSectionMap_equations K (A K) (Q K) e (i b k) he
  let rad : (L K b k)ˣ := hUnit.unit
  have hRad : (rad : L K b k) =
      algebraMap (WChartRing K) (L K b k)
        (Polynomial.C (originalCobleActualEulerBranchOtherFactors K (i b k))) := hUnit.unit_spec
  have hR' : originalCobleActualEiCommonWChartRingMap K (D K b k) (T K).val g u₀ =
      algebraMap (WChartRing K) (L K b k) (Y K-Polynomial.C (Polynomial.C (a K (i b k)))) * ↑rad := by
    rw [hRad]
    exact hR
  have hS' : originalCobleActualEiCommonWChartRingMap K (D K b k) (T K).val g v₀ =
      algebraMap (WChartRing K) (L K b k) (Z K-(Y K)^2) * ↑(1 : (L K b k)ˣ) := by
    rw [Units.val_one,mul_one]
    exact hS
  exact original_coble_actual_extending_W_branch_weight_from_physical_contact
    K (v K) k d t P₀ (T K) (a K (i b k)) z y (D K b k) hx hy hD g hg u₀ v₀ hJ hV
    rad 1 hR' hS' m

end EPIPaperISexticProj.E0AlgebraicSpecialization
