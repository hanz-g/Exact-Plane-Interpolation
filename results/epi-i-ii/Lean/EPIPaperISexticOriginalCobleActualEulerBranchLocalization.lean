import EPIPaperISexticOriginalCobleOriginalGammaActualCoframeOverlap

/-! Exact local principal neighborhood of each of the original twenty
branch contacts in the finite (y,z) chart. The denominator is the
product of y and the other nineteen conductor factors. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped Polynomial BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a := originalCobleEulerAllBranchParameter K
private abbrev R := (K[X])[X]

def originalCobleActualEulerBranchOtherFactors (i : ActualE0BranchIndex) : K[X] :=
  ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a K j))

theorem originalCobleActualEulerBranchOtherFactors_at_branch_ne_zero (i : ActualE0BranchIndex) :
    (originalCobleActualEulerBranchOtherFactors K i).eval (a K i) ≠ 0 := by
  classical
  rw [originalCobleActualEulerBranchOtherFactors,Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  simpa only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using
    (sub_ne_zero.mpr (fun h : a K i = a K j =>
      (Finset.mem_erase.mp hj).1 ((twenty_squares K (congrArg (fun x : K => x^2) h)).symm)))

def originalCobleActualEulerBranchDenominator (i : ActualE0BranchIndex) : R K :=
  Polynomial.C (Polynomial.X * originalCobleActualEulerBranchOtherFactors K i)

theorem originalCobleActualEulerBranchDenominator_at_branch_ne_zero (i : ActualE0BranchIndex) :
    Polynomial.eval₂RingHom (Polynomial.evalRingHom (a K i)) ((a K i)^2)
      (originalCobleActualEulerBranchDenominator K i) ≠ 0 := by
  have ha : a K i ≠ 0 := EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
  change (Polynomial.C (Polynomial.X * originalCobleActualEulerBranchOtherFactors K i)).eval₂ _ _ ≠ 0
  rw [Polynomial.eval₂_C]
  change ((Polynomial.X * originalCobleActualEulerBranchOtherFactors K i).eval (a K i)) ≠ 0
  rw [Polynomial.eval_mul,Polynomial.eval_X]
  exact mul_ne_zero ha (originalCobleActualEulerBranchOtherFactors_at_branch_ne_zero K i)

abbrev originalCobleActualEulerBranchLocalRing (i : ActualE0BranchIndex) :=
  Localization.Away (originalCobleActualEulerBranchDenominator K i)
private abbrev L := originalCobleActualEulerBranchLocalRing K
private abbrev ι (i : ActualE0BranchIndex) : R K →+* L K i := algebraMap _ _
private abbrev p (i : ActualE0BranchIndex) : K[X] →+* L K i := (ι K i).comp Polynomial.C

theorem originalCobleActualEulerBranchLocal_units (i : ActualE0BranchIndex) :
    IsUnit (p K i Polynomial.X) ∧ IsUnit (p K i (originalCobleActualEulerBranchOtherFactors K i)) := by
  have h : IsUnit (ι K i (Polynomial.C (Polynomial.X*originalCobleActualEulerBranchOtherFactors K i))) :=
    IsLocalization.Away.algebraMap_isUnit (S := L K i) (originalCobleActualEulerBranchDenominator K i)
  have hh : p K i Polynomial.X * p K i (originalCobleActualEulerBranchOtherFactors K i) =
      ι K i (Polynomial.C (Polynomial.X*originalCobleActualEulerBranchOtherFactors K i)) :=
    (map_mul (p K i) _ _).symm
  rw [← hh] at h
  exact ⟨isUnit_of_dvd_unit (dvd_mul_right _ _) h,isUnit_of_dvd_unit (dvd_mul_left _ _) h⟩

def originalCobleActualEulerBranchBaseMap (i : ActualE0BranchIndex) : SrcA K →+* L K i := by
  letI : Algebra (SrcZ K) (SrcA K) := (zToA K).toAlgebra
  letI : IsLocalization.Away (zCoord K) (SrcA K) := AChart_localization K
  let g : SrcZ K →+* L K i := (p K i).comp (zEval K).toRingHom
  have h : IsUnit (g (zCoord K)) := by
    change IsUnit (p K i (zEval K (zCoord K)))
    rw [zEval_zCoord]
    exact (originalCobleActualEulerBranchLocal_units K i).1
  exact IsLocalization.Away.lift (S := SrcA K) (g := g) (zCoord K) h

theorem originalCobleActualEulerBranchBaseMap_polynomial (i : ActualE0BranchIndex) (f : K[X]) :
    originalCobleActualEulerBranchBaseMap K i (actualAChartXZPolynomial K f) = p K i f := by
  let : Algebra (SrcZ K) (SrcA K) := (zToA K).toAlgebra
  let : IsLocalization.Away (zCoord K) (SrcA K) := AChart_localization K
  let g : SrcZ K →+* L K i := (p K i).comp (zEval K).toRingHom
  have h : IsUnit (g (zCoord K)) := by
    change IsUnit (p K i (zEval K (zCoord K)))
    rw [zEval_zCoord]
    exact (originalCobleActualEulerBranchLocal_units K i).1
  change IsLocalization.Away.lift (S := SrcA K) (g := g) (zCoord K) h
    (algebraMap (SrcZ K) (SrcA K) (zPoly K f)) = _
  refine (IsLocalization.Away.lift_eq (S := SrcA K) (g := g) (zCoord K) h (zPoly K f)).trans ?_
  exact congrArg (p K i) (DFunLike.congr_fun (zEval_zPoly K) f)

theorem originalCobleActualEulerBranchBaseMap_y (i : ActualE0BranchIndex) :
    originalCobleActualEulerBranchBaseMap K i (aChartT K) = p K i Polynomial.X :=
  (congrArg (originalCobleActualEulerBranchBaseMap K i) (actualAChartXZPolynomial_X K)).symm.trans
    (originalCobleActualEulerBranchBaseMap_polynomial K i Polynomial.X)

theorem originalCobleActualEulerBranchBaseMap_radius (i : ActualE0BranchIndex) :
    originalCobleActualEulerBranchBaseMap K i (originalCobleCoframePolyFiniteA K) =
      ι K i (Polynomial.C Polynomial.X-Polynomial.C (Polynomial.C (a K i))) *
        p K i (originalCobleActualEulerBranchOtherFactors K i) := by
  classical
  have hp : originalCobleEulerAllBranchPolynomial K =
      (Polynomial.X-Polynomial.C (a K i))*originalCobleActualEulerBranchOtherFactors K i :=
    (Finset.mul_prod_erase Finset.univ (fun j : ActualE0BranchIndex =>
      Polynomial.X-Polynomial.C (a K j)) (Finset.mem_univ i)).symm
  rw [originalCobleCoframePolyFiniteA,originalCobleActualEulerBranchBaseMap_polynomial,hp,map_mul]
  exact congrArg (fun z => z*p K i (originalCobleActualEulerBranchOtherFactors K i))
    ((map_sub (p K i) _ _).trans (map_sub (ι K i) _ _).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
