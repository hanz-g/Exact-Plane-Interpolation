import EPIPaperISexticOriginalCobleOppositeCompletedConstructedArray
import EPIPaperICobleWLocalCompletedShiftWeight
import EPICobleFractionalTriangularEigenOrder

/-! Original §13.4 local order exchange, applied to the old actual
polynomial expressed in the same completed homogeneous chart. The
literal old-chart polynomial equality is explicit; no assumption
of integrality of the inverse eigen coefficients is made. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.CobleOppositeRuling EPI.CobleFractionalOrderTransfer
open EPI.CobleOppositeActualFormalSquareRoot EPI.CobleWeightedPolynomialCoefficientIdeal
open EPIPaperI.CobleWBranchSeries
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev L := CobleCompletedZFrac K
private abbrev e := cobleCompletionInto K
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i

def originalCompletedShiftedHomogeneousEval (i : ActualE0BranchIndex) :
    MvPolynomial (Fin 2) (L K) →+* (L K)[X] :=
  MvPolynomial.eval₂Hom Polynomial.C
    (Fin.cases 1 (fun _ => Polynomial.X+Polynomial.C (e K (completedOppositeRoot K i))))

theorem original_completed_shifted_eigen_expansion_eval
    (i : ActualE0BranchIndex) (h : ℕ) (b : Fin (h+1) → L K) :
    originalCompletedShiftedHomogeneousEval K i
      (∑ j : Fin (h+1), MvPolynomial.C (b j)*(completedOppositeFormMinus K i)^j.val *
        (completedOppositeFormPlus K i)^(h-j.val)) =
      triangularEigenExpansion h (e K (2*completedOppositeRoot K i)) b := by
  let ψ := e K (completedOppositeRoot K i)
  let H := originalCompletedShiftedHomogeneousEval K i
  have hX₀ : H (MvPolynomial.X 0) = 1 := MvPolynomial.eval₂Hom_X' _ _ _
  have hX₁ : H (MvPolynomial.X 1) = Polynomial.X+Polynomial.C ψ := MvPolynomial.eval₂Hom_X' _ _ _
  have hC (r : L K) : H (MvPolynomial.C r) = Polynomial.C r := MvPolynomial.eval₂Hom_C _ _ _
  have hm : H (completedOppositeFormMinus K i) = Polynomial.X := by
    change H (MvPolynomial.X 1-MvPolynomial.C ψ*MvPolynomial.X 0) = _
    rw [map_sub,map_mul,hC,hX₀,hX₁,mul_one,add_sub_cancel_right]
  have hp : H (completedOppositeFormPlus K i) = Polynomial.X+Polynomial.C (e K (2*completedOppositeRoot K i)) := by
    change H (MvPolynomial.X 1+MvPolynomial.C ψ*MvPolynomial.X 0) = _
    rw [map_add,map_mul,hC,hX₀,hX₁,mul_one]
    have h₂ : Polynomial.C (e K (2*completedOppositeRoot K i)) = 2*Polynomial.C ψ := by
      simp only [map_mul,map_ofNat,ψ]
    rw [h₂]
    ring
  change H _ = _
  rw [map_sum,triangularEigenExpansion]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_mul,map_pow,map_pow,hC,hm,hp,mul_assoc]

theorem original_actual_old_weight_implies_inverse_opposite_eigen_orders
    (i : ActualE0BranchIndex) (h q t : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ)=2*(h : ℤ)-u₀)
    (F : BinaryForm (RatFunc K) h) (rows : Fin (q+1) → K[X])
    (hOld : (branchParameter K)^t ∣
      branchSeriesMap K (a K i) (originalGraphExpandedPolynomial K q rows))
    (hActual : (completedShiftMap K (a K i) (originalGraphExpandedPolynomial K q rows)).map (e K) =
      originalCompletedShiftedHomogeneousEval K i
        (MvPolynomial.map (originalCobleOppositeCompletedRatMap K i) F.val)) :
    ∀ j : Fin (h+1), FractionalAtLeast (e K) PowerSeries.X
      (u₀-2*((h : ℤ)-(j.val : ℤ))).toNat
      (originalCompletedEigenArray K i h ((originalCobleOppositeFractionTransform K h u₀).symm F) j) := by
  let G := (originalCobleOppositeFractionTransform K h u₀).symm F
  let b (j : Fin (h+1)) := originalCompletedEigenCoefficient K i h u₀
    (originalCompletedEigenArray K i h G j) j
  let P := completedShiftMap K (a K i) (originalGraphExpandedPolynomial K q rows)
  have ha : a K i ≠ 0 :=
    EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
  have hu : IsUnit (2*completedOppositeRoot K i : PowerSeries K) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_mul,map_ofNat,formalRoot_constant]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero two_ne_zero ha)
  have hW := actual_completed_shift_weight_of_branch_series K (a K i) ha q t rows hOld
  have he := (original_opposite_completed_coefficients_and_weight_exchange K i h t u₀ ht G).1
  dsimp only [G] at he
  rw [LinearEquiv.apply_symm_apply] at he
  have hRead : P.map (e K) =
      triangularEigenExpansion h (e K (2*completedOppositeRoot K i)) b :=
    hActual.trans ((congrArg (originalCompletedShiftedHomogeneousEval K i) he).trans
      (original_completed_shifted_eigen_expansion_eval K i h b))
  have hB := integral_weighted_polynomial_forces_fractional_eigen_orders (e K) PowerSeries.X
    (2*completedOppositeRoot K i) hu h t P b hW hRead
  apply (original_completed_opposite_expansion_order_iff K i h t u₀ ht
    (originalCompletedEigenArray K i h G)).mp
  intro j
  have hNat : ((t : ℤ)-2*(j.val : ℤ)).toNat = t-2*j.val := by omega
  rw [hNat]
  exact hB j

end EPIPaperISexticProj.E0AlgebraicSpecialization
