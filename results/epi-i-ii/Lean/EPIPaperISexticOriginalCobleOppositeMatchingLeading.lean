import EPIPaperISexticOriginalCobleOppositeLeadingDeterminant
import EPIPaperISexticOriginalCobleOppositeLeadingBranchSeries
import EPIPaperISexticOriginalCobleOppositeBranchBaseCoefficient
import EPICobleHomogeneousBalancedLeadingPowerCancellation
import EPICobleSignedFieldLeadingFromBalanced
import EPIPaperICobleWCanonicalGraphRowExpansion
import EPICobleBivariatePolynomialCoefficientTable

/-! Original leading equation for the actual (13.5) inverse: A_a = P′(a)^t Φ₀(a)^ϖ J_a, and the
genuine degree cutoff. The cleared transformation equality is supplied by its own exact
polynomial producer. No equality of the two branch values is assumed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial EPIPaperI.CobleWBranchSeries
open EPI.CobleHomogeneousLeadingPowerCancellation
open EPI.CobleOppositeMatchingPolynomialNormalization
open EPI.CobleBivariatePolynomialCoefficientTable
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev P₂ := originalCobleOppositeP2 K

def originalCobleOppositeMatchingJ (i : ActualE0BranchIndex) (G : WChartRing K)
    (h p : ℕ) (u₀ : ℤ) (w : ℕ) (φ : K) : K[X] :=
  oppositeSignedMatchingPolynomial (a K i) (originalCobleOppositeLeadingGraphC K i)
    ((P K).eval (-a K i)) φ h w u₀
      (fun j => (bivariateBaseCoefficient K G p j.val).eval ((a K i)^2))

private theorem common_scalar_homogeneous_sum {R : Type u} [CommRing R]
    (h : ℕ) (r A B : R) (c : Fin (h+1) → R) :
    (∑ j : Fin (h+1), c j*(r*A)^(h-j.val)*(r*B)^j.val) =
      r^h*(∑ j : Fin (h+1), c j*A^(h-j.val)*B^j.val) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow,mul_pow]
  calc
    _ = (r^(h-j.val)*r^j.val)*(c j*A^(h-j.val)*B^j.val) := by ac_rfl
    _ = _ := by
      rw [← pow_add,Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)]

theorem original_Coble_opposite_matching_J_actual_leading_signed
    (i : ActualE0BranchIndex) (F G : WChartRing K)
    (h q p t : ℕ) (u₀ : ℤ) (w : ℕ) (ht : (t : ℤ)+u₀=2*(h : ℤ)) (φ : K) (hφ : φ ≠ 0)
    (hFq : F.natDegree ≤ q)
    (hOrder : (branchParameter K)^t ∣ branchSeriesMap K (a K i) F)
    (hClr : ((P₂ K).eval₂ (pointConst K) (branchZ K (a K i)))^u₀.toNat*
        branchSeriesMap K (a K i) F =
      ((P₂ K).eval₂ (pointConst K) (branchZ K (a K i)))^(-u₀).toNat *
      (∑ j : Fin (h+1),
        (bivariateBaseCoefficient K G p j.val).eval₂ (pointConst K) (branchZ K (a K i))*
          (originalCobleOppositeBranchS0 K i)^(h-j.val)*(originalCobleOppositeBranchS1 K i)^j.val)) :
    PowerSeries.coeff t (branchSeriesMap K (a K i) F) =
      Polynomial.C (((P K).derivative.eval (a K i))^t*φ^w)*
        originalCobleOppositeMatchingJ K i G h p u₀ w φ ∧
      (originalCobleOppositeMatchingJ K i G h p u₀ w φ).natDegree ≤ min h (t/2) := by
  let x := a K i
  let d := (P K).derivative.eval x
  let m := (P K).eval (-x)
  let c := originalCobleOppositeLeadingGraphC K i
  let L₀ : K[X] := 1+Polynomial.C c*Polynomial.X
  let L₁ : K[X] := Polynomial.C x*(1-Polynomial.C c*Polynomial.X)
  let α : K[X] := Polynomial.C (d^2)*L₀
  let β : K[X] := Polynomial.C (d^2)*L₁
  let Cj (j : Fin (h+1)) := (bivariateBaseCoefficient K G p j.val).eval₂ (pointConst K) (branchZ K x)
  let vj (j : Fin (h+1)) := (bivariateBaseCoefficient K G p j.val).eval (x^2)
  let W := branchParameter K
  let T := branchTheta K
  obtain ⟨rD,hD⟩ := original_coble_opposite_branch_P2_leading K i
  obtain ⟨⟨r₀,h₀⟩,⟨r₁,h₁⟩⟩ := original_coble_opposite_branch_series_leading_rows K i
  have hα : PowerSeries.C α =
      pointConst K (d^2)*(1+pointConst K c*T) := by
    change PowerSeries.C (Polynomial.C (d^2)*(1+Polynomial.C c*Polynomial.X)) =
      PowerSeries.C (Polynomial.C (d^2))*(1+PowerSeries.C (Polynomial.C c)*PowerSeries.C Polynomial.X)
    simp only [map_mul,map_add,map_one]
  have hβ : PowerSeries.C β =
      pointConst K (x*d^2)*(1-pointConst K c*T) := by
    change PowerSeries.C (Polynomial.C (d^2)*(Polynomial.C x*(1-Polynomial.C c*Polynomial.X))) =
      PowerSeries.C (Polynomial.C (x*d^2))*(1-PowerSeries.C (Polynomial.C c)*PowerSeries.C Polynomial.X)
    simp only [map_mul,map_sub,map_one]
    rw [← mul_assoc,mul_comm (PowerSeries.C (Polynomial.C (d^2))) (PowerSeries.C (Polynomial.C x))]
  have hD' : (P₂ K).eval₂ (pointConst K) (branchZ K x) =
      W*PowerSeries.C (Polynomial.C (d*m))+W^2*rD := hD
  have h₀' : originalCobleOppositeBranchS0 K i = W^2*PowerSeries.C α+W^3*r₀ := by
    rw [hα,← mul_assoc]
    exact h₀
  have h₁' : originalCobleOppositeBranchS1 K i = W^2*PowerSeries.C β+W^3*r₁ := by
    rw [hβ,← mul_assoc]
    exact h₁
  have hLeading := homogeneous_balanced_leading_powerSeries h t u₀.toNat (-u₀).toNat (by omega) (Polynomial.C (d*m)) α β
    ((P₂ K).eval₂ (pointConst K) (branchZ K x))
    (originalCobleOppositeBranchS0 K i) (originalCobleOppositeBranchS1 K i)
    (branchSeriesMap K x F) rD r₀ r₁ Cj hD' h₀' h₁' hOrder hClr
  have hCj (j : Fin (h+1)) : PowerSeries.constantCoeff (Cj j) = Polynomial.C (vj j) :=
    branch_base_coefficient_constant_at_square K x _
  simp only [hCj] at hLeading
  change (Polynomial.C (d*m))^u₀.toNat * PowerSeries.coeff t (branchSeriesMap K x F) =
    (Polynomial.C (d*m))^(-u₀).toNat * (∑ j : Fin (h+1), Polynomial.C (vj j)*(Polynomial.C (d^2)*L₀)^(h-j.val)*
      (Polynomial.C (d^2)*L₁)^j.val) at hLeading
  rw [common_scalar_homogeneous_sum] at hLeading
  have hLead' : Polynomial.C ((d*m)^u₀.toNat)*PowerSeries.coeff t (branchSeriesMap K x F) =
      Polynomial.C ((d*m)^(-u₀).toNat)*(Polynomial.C ((d^2)^h)*oppositeMatchingNumerator x c h vj) := by
    simpa only [map_pow,oppositeMatchingNumerator,L₀,L₁] using hLeading
  have hd : d ≠ 0 := originalCobleEulerAllBranchPolynomial_derivative_eval_ne_zero K i
  have hm : m ≠ 0 := by
    unfold m P originalCobleEulerAllBranchPolynomial
    rw [Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    intro hz
    have h' : -x = a K j := sub_eq_zero.mp hz
    have hi : i=j := twenty_squares K ((neg_sq x).symm.trans (congrArg (fun y : K => y^2) h'))
    have hx : x ≠ 0 :=
      EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
    have hn : -x = x := by
      rw [← hi] at h'
      exact h'
    apply mul_ne_zero (two_ne_zero : (2:K) ≠ 0) hx
    calc
      (2:K)*x = x+x := two_mul x
      _ = -x+x := congrArg (fun r : K => r+x) hn.symm
      _ = 0 := neg_add_cancel x
  have hS := signed_field_leading_from_balanced (d*m) (mul_ne_zero hd hm) u₀
    (PowerSeries.coeff t (branchSeriesMap K x F)) (Polynomial.C ((d^2)^h)*oppositeMatchingNumerator x c h vj) hLead'
  have hJ := normalized_signed_matching_from_leading d m φ x c hd hm hφ h t w u₀ ht vj
    (PowerSeries.coeff t (branchSeriesMap K x F)) hS
  have hDeg : (originalCobleOppositeMatchingJ K i G h p u₀ w φ).natDegree ≤ h :=
    oppositeSignedMatchingPolynomial_degree_le x c m φ h w u₀ vj
  have hDegA : (PowerSeries.coeff t (branchSeriesMap K x F)).natDegree ≤ t/2 := by
    rw [← original_graph_canonical_rows_reconstruct K q F hFq]
    exact branchSeriesCoeff_of_graphRows_degree K x q (originalCanonicalGraphRows K q F) t
  let J := originalCobleOppositeMatchingJ K i G h p u₀ w φ
  have hJ' : PowerSeries.coeff t (branchSeriesMap K x F) = Polynomial.C (d^t*φ^w)*J := hJ
  refine ⟨hJ',le_min hDeg ?_⟩
  by_cases h0 : J = 0
  · change J.natDegree ≤ t/2
    rw [h0,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  have hSc : Polynomial.C (d^t*φ^w) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hφ))
  rw [hJ',Polynomial.natDegree_mul hSc h0,Polynomial.natDegree_C,zero_add] at hDegA
  exact hDegA

end EPIPaperISexticProj.E0AlgebraicSpecialization
