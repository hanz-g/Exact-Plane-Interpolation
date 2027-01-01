import EPIPaperISexticOriginalCobleOppositeManuscriptJDefinitions
import EPIPaperISexticOriginalCobleOppositeClearedBranchEvaluation
import EPIPaperISexticOriginalCobleOppositeLeadingDeterminant
import EPICobleHomogeneousLeadingPowerCancellationSigned

/-! The exact signed leading branch relation of (13.5), on the
original twenty labelled actual parameters. No sign restriction on u.
The polynomial numerator is the manuscript homogeneous evaluation at
[a(1-cθ):1+cθ] with the same original parameter and c. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open EPI.CobleBivariatePolynomialCoefficientTable EPI.CobleHomogeneousLeadingPowerCancellation
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev leadingBranchParamCrit (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev leadingBranchPolyCrit := originalCobleEulerAllBranchPolynomial K
private abbrev leadingBranchP2Crit := originalCobleOppositeP2 K
private abbrev leadingBranchGraphCCrit (i : ActualE0BranchIndex) := originalCobleOppositeLeadingGraphC K i

omit [CharZero K] [IsAlgClosed K] in
theorem original_coble_branchZ_constCoeff_eval₂ (x : K) (T : K[X]) :
    PowerSeries.constantCoeff (T.eval₂ (pointConst K) (branchZ K x)) =
      Polynomial.C (T.eval (x^2)) := by
  let f : K[X] →+* K[X] := (PowerSeries.constantCoeff (R := K[X])).comp
    (Polynomial.eval₂RingHom (pointConst K) (branchZ K x))
  let g : K[X] →+* K[X] := Polynomial.C.comp (Polynomial.evalRingHom (x^2))
  have hZ := RingHom.congr_fun (branchSeriesMap_constantCoeff K x) (Z K)
  change PowerSeries.constantCoeff (branchSeriesMap K x (Z K)) =
    Polynomial.C ((Polynomial.X : WChartRing K).eval₂ (Polynomial.evalRingHom x) (x^2)) at hZ
  rw [branchSeriesMap_Z,Polynomial.eval₂_X] at hZ
  have he : f = g := by
    apply Polynomial.ringHom_ext
    · intro c
      change PowerSeries.constantCoeff ((Polynomial.C c).eval₂ (pointConst K) (branchZ K x)) =
        Polynomial.C ((Polynomial.C c).eval (x^2))
      rw [Polynomial.eval₂_C,Polynomial.eval_C]
      exact PowerSeries.constantCoeff_C _
    · change PowerSeries.constantCoeff ((Polynomial.X : K[X]).eval₂ (pointConst K) (branchZ K x)) =
        Polynomial.C ((Polynomial.X : K[X]).eval (x^2))
      rw [Polynomial.eval₂_X,Polynomial.eval_X]
      exact hZ
  exact RingHom.congr_fun he T

private theorem original_Coble_opposite_leading_rows_in_C
    (i : ActualE0BranchIndex) :
    let p := (leadingBranchPolyCrit K).derivative.eval (leadingBranchParamCrit K i)
    let A : K[X] := Polynomial.C (p^2)*(1+Polynomial.C (leadingBranchGraphCCrit K i)*Polynomial.X)
    let B : K[X] := Polynomial.C (p^2)*(Polynomial.C (leadingBranchParamCrit K i)*(1-Polynomial.C (leadingBranchGraphCCrit K i)*Polynomial.X))
    (∃ r : BranchSeries K, originalCobleOppositeBranchS0 K i =
      PowerSeries.X^2*PowerSeries.C A+PowerSeries.X^3*r) ∧
    (∃ r : BranchSeries K, originalCobleOppositeBranchS1 K i =
      PowerSeries.X^2*PowerSeries.C B+PowerSeries.X^3*r) := by
  let p := (leadingBranchPolyCrit K).derivative.eval (leadingBranchParamCrit K i)
  obtain ⟨⟨r,h₀⟩,⟨s,h₁⟩⟩ := original_coble_opposite_branch_series_leading_rows K i
  refine ⟨⟨r,?_⟩,⟨s,?_⟩⟩
  · simpa only [pointConst,RingHom.comp_apply,branchTheta,map_mul,map_add,map_one,mul_assoc] using h₀
  · simpa only [pointConst,RingHom.comp_apply,branchTheta,map_mul,map_sub,map_one,mul_assoc,mul_left_comm] using h₁

theorem original_Coble_opposite_branch_leading_sum
    (i : ActualE0BranchIndex) (G : WChartRing K) (h p : ℕ) :
    let d := (leadingBranchPolyCrit K).derivative.eval (leadingBranchParamCrit K i)
    let A : K[X] := Polynomial.C (d^2)*(1+Polynomial.C (leadingBranchGraphCCrit K i)*Polynomial.X)
    let B : K[X] := Polynomial.C (d^2)*(Polynomial.C (leadingBranchParamCrit K i)*(1-Polynomial.C (leadingBranchGraphCCrit K i)*Polynomial.X))
    (∑ j : Fin (h+1), PowerSeries.constantCoeff
      ((bivariateBaseCoefficient K G p j.val).eval₂ (pointConst K) (branchZ K (leadingBranchParamCrit K i))) *
      A^(h-j.val)*B^j.val) =
      Polynomial.C (d^(2*h))*originalCobleOppositeBranchRowNumerator K i G h p := by
  let d := (leadingBranchPolyCrit K).derivative.eval (leadingBranchParamCrit K i)
  let L : K[X] := Polynomial.C (d^2)
  let A : K[X] := 1+Polynomial.C (leadingBranchGraphCCrit K i)*Polynomial.X
  let B : K[X] := Polynomial.C (leadingBranchParamCrit K i)*(1-Polynomial.C (leadingBranchGraphCCrit K i)*Polynomial.X)
  have hL : L^h = Polynomial.C (d^(2*h)) := by
    change (Polynomial.C (d^2))^h = _
    exact (map_pow (Polynomial.C : K →+* K[X]) (d^2) h).symm.trans
      (congrArg (Polynomial.C : K →+* K[X]) (pow_mul d 2 h).symm)
  unfold originalCobleOppositeBranchRowNumerator
  change (∑ j : Fin (h+1), PowerSeries.constantCoeff
      ((bivariateBaseCoefficient K G p j.val).eval₂ (pointConst K) (branchZ K (leadingBranchParamCrit K i))) *
      (L*A)^(h-j.val)*(L*B)^j.val) =
      Polynomial.C (d^(2*h))*(∑ j : Fin (h+1),
        Polynomial.C ((bivariateBaseCoefficient K G p j.val).eval ((leadingBranchParamCrit K i)^2))*A^(h-j.val)*B^j.val)
  rw [← hL, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [original_coble_branchZ_constCoeff_eval₂,mul_pow,mul_pow]
  let c := Polynomial.C ((bivariateBaseCoefficient K G p j.val).eval ((leadingBranchParamCrit K i)^2))
  calc
    _ = (L^(h-j.val)*L^j.val)*(c*A^(h-j.val)*B^j.val) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)]

theorem original_Coble_actual_13_5_signed_leading_coefficient
    (i : ActualE0BranchIndex) (F G : WChartRing K) (h q p t : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ)+u₀=2*(h : ℤ))
    (hFq : F.natDegree ≤ q) (hFh : ∀ k, (F.coeff k).natDegree ≤ h)
    (hWeight : (branchParameter K)^t ∣ branchSeriesMap K (leadingBranchParamCrit K i) F)
    (hTransform : originalCobleOppositeFractionTransform K h u₀
      (originalCobleWPolynomialBinaryForm K G h p) = originalCobleWPolynomialBinaryForm K F h q) :
    let d := (leadingBranchPolyCrit K).derivative.eval (leadingBranchParamCrit K i)
    let m := (leadingBranchPolyCrit K).eval (-leadingBranchParamCrit K i)
    (Polynomial.C (d*m))^u₀.toNat * PowerSeries.coeff t (branchSeriesMap K (leadingBranchParamCrit K i) F) =
      (Polynomial.C (d*m))^(-u₀).toNat * (Polynomial.C (d^(2*h))*
        originalCobleOppositeBranchRowNumerator K i G h p) := by
  let d := (leadingBranchPolyCrit K).derivative.eval (leadingBranchParamCrit K i)
  let m := (leadingBranchPolyCrit K).eval (-leadingBranchParamCrit K i)
  let A : K[X] := Polynomial.C (d^2)*(1+Polynomial.C (leadingBranchGraphCCrit K i)*Polynomial.X)
  let B : K[X] := Polynomial.C (d^2)*(Polynomial.C (leadingBranchParamCrit K i)*(1-Polynomial.C (leadingBranchGraphCCrit K i)*Polynomial.X))
  let D := (leadingBranchP2Crit K).eval₂ (pointConst K) (branchZ K (leadingBranchParamCrit K i))
  let S₀ := originalCobleOppositeBranchS0 K i
  let S₁ := originalCobleOppositeBranchS1 K i
  let c := fun j : Fin (h+1) => (bivariateBaseCoefficient K G p j.val).eval₂
    (pointConst K) (branchZ K (leadingBranchParamCrit K i))
  obtain ⟨rD,hD⟩ := original_coble_opposite_branch_P2_leading K i
  obtain ⟨⟨r₀,h₀⟩,⟨r₁,h₁⟩⟩ := original_Coble_opposite_leading_rows_in_C K i
  have he := original_Coble_actual_13_5_cleared_branch_identity_signed K i F G h q p u₀ hFq hFh hTransform
  have hL := homogeneous_leading_powerSeries_signed h t u₀ ht (Polynomial.C (d*m)) A B D S₀ S₁
    (branchSeriesMap K (leadingBranchParamCrit K i) F) rD r₀ r₁ c hD h₀ h₁ hWeight he
  exact hL.trans (congrArg ((Polynomial.C (d*m))^(-u₀).toNat * ·)
    (original_Coble_opposite_branch_leading_sum K i G h p))

end EPIPaperISexticProj.E0AlgebraicSpecialization
