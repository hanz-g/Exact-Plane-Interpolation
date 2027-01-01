import EPIPaperISexticOriginalCobleWPolynomialBinaryForm
import EPIPaperISexticOriginalCobleOppositeActualLocalWeightedTransfer

/-! The old W polynomial's homogeneous coefficient table is exactly
the same polynomial after actual completion y=ψ+e, z=a²+ζ.
This discharges the literal representation gate of the local
opposite weighted-order transfer. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open EPI.CobleBivariatePolynomialCoefficientTable
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev L := CobleCompletedZFrac K
private abbrev e := cobleCompletionInto K
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev into := algebraMap (Polynomial K) (RatFunc K)

theorem original_W_binary_completed_representation
    (i : ActualE0BranchIndex) (P : WChartRing K) (h q : ℕ)
    (hP : P.natDegree ≤ q) (hCoe : ∀ k : ℕ, (P.coeff k).natDegree ≤ h) :
    (completedShiftMap K (a K i) P).map (e K) =
      originalCompletedShiftedHomogeneousEval K i
        (MvPolynomial.map (originalCobleOppositeCompletedRatMap K i)
          (originalCobleWPolynomialBinaryForm K P h q).val) := by
  let a₀ := a K i
  let ψ := completedOppositeRoot K i
  let E : (PowerSeries K)[X] →+* (L K)[X] := Polynomial.mapRingHom (e K)
  let f : K →+* (L K)[X] := Polynomial.C.comp ((e K).comp PowerSeries.C)
  let y : (L K)[X] := Polynomial.X+Polynomial.C (e K ψ)
  let z : (L K)[X] := Polynomial.C (e K (PowerSeries.C (a₀^2)+PowerSeries.X))
  let H := originalCompletedShiftedHomogeneousEval K i
  let j := originalCobleOppositeCompletedRatMap K i
  have hF : E.comp (completedShiftYMap K a₀) = Polynomial.eval₂RingHom f y := by
    apply Polynomial.ringHom_ext
    · intro c
      change Polynomial.map (e K)
        ((Polynomial.C c).eval₂ (Polynomial.C.comp PowerSeries.C) (completedShiftY K a₀)) =
        (Polynomial.C c).eval₂ f y
      rw [Polynomial.eval₂_C,Polynomial.eval₂_C]
      change Polynomial.map (e K) (Polynomial.C (PowerSeries.C c)) = _
      rw [Polynomial.map_C]
      rfl
    · change Polynomial.map (e K)
        (Polynomial.X.eval₂ (Polynomial.C.comp PowerSeries.C) (completedShiftY K a₀)) =
        Polynomial.X.eval₂ f y
      rw [Polynomial.eval₂_X,Polynomial.eval₂_X]
      unfold completedShiftY y ψ
      rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  have hLeft :
      (completedShiftMap K a₀ P).map (e K) =
        ∑ k ∈ Finset.range (h+1), (bivariateBaseCoefficient K P q k).eval₂ f z*y^k := by
    change E (P.eval₂ (completedShiftYMap K a₀)
      (Polynomial.C (PowerSeries.C (a₀^2)+PowerSeries.X))) = _
    rw [Polynomial.hom_eval₂,hF,show E (Polynomial.C (PowerSeries.C (a₀^2)+PowerSeries.X)) = z from
      Polynomial.map_C (e K)]
    exact bivariate_eval₂_same_coefficient_table K P h q hP hCoe f y z
  have hBase (p : K[X]) : p.eval₂ f z = Polynomial.C (j (into K p)) := by
    rw [cobleRatFuncToCompletion_polynomial K (a₀^2) p]
    change p.eval₂ f z = (Polynomial.C.comp (e K)) (p.eval₂ PowerSeries.C
      (PowerSeries.C (a₀^2)+PowerSeries.X))
    rw [Polynomial.hom_eval₂]
    rfl
  have hRight :
      H (MvPolynomial.map j (originalCobleWPolynomialBinaryForm K P h q).val) =
        ∑ k : Fin (h+1), (bivariateBaseCoefficient K P q (h-k.val)).eval₂ f z*y^(h-k.val) := by
    change H (MvPolynomial.map j
      (∑ k : Fin (h+1), MvPolynomial.monomial (binaryCoeffExponent h k)
        (into K (bivariateBaseCoefficient K P q (h-k.val))))) = _
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [binary_monomial_eq_two_powers]
    have hX₀ : H (MvPolynomial.X 0) = 1 := MvPolynomial.eval₂Hom_X' _ _ _
    have hX₁ : H (MvPolynomial.X 1) = y := MvPolynomial.eval₂Hom_X' _ _ _
    have hC (r : L K) : H (MvPolynomial.C r) = Polynomial.C r := MvPolynomial.eval₂Hom_C _ _ _
    simp only [map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_X,hX₀,hX₁,hC,one_pow,mul_one,hBase]
  rw [hLeft,hRight,← Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (bivariateBaseCoefficient K P q k).eval₂ f z*y^k) (h+1)]
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [Fin.revPerm_apply,Fin.val_rev]
  have hk : h+1-(k.val+1) = h-k.val := by omega
  rw [hk]

end EPIPaperISexticProj.E0AlgebraicSpecialization
