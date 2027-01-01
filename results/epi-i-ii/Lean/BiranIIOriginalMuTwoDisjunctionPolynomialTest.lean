import BiranIIOriginalMaximumExcessPolynomialTest

/-! The original two-special obstruction for a common bound parameter
μ, with both strict-margin alternatives. This is the parameter
extension of the checked degree-only maximum-excess proof: the
same signed original systems, exact fees, parity and intersection
shift, with the two actual (11.6) bounds as its input. -/
namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open EPI.Collision EPIShared.ActualAtSitesMatrix EPI.Quartet.Asymptotic
open BiranII.OriginalClusterOrderAtSigned BiranII.OriginalSignedTransitionAdjointNorm
open BiranII.OriginalSignedModifiedIntersectionShift
open Module LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section

variable {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J] [DecidableEq J]

theorem actual_original_mu_two_disjunction_polynomial_test
    (u : I ⊕ J → K × K) (n : I → ℕ) (q : J → Cluster K) (d : ℕ)
    (R ε μ : ℝ) (hR : 0 < R) (hε : 0 < ε) (hHeights : Heights q)
    (hErr : 14*(Fintype.card J : ℝ)/R ≤ ε) (hFour : 4/R ≤ ε) :
    let x := transform (ray R (totalWeight n q))
    let δ (A B : Finset (Odd q)) (C : Finset (Even q)) (j : J) : ℤ := by
      classical
      exact if lowers q B j then -1 else if raises q A C j then 1 else 0
    let nV (A B : Finset (Odd q)) (C : Finset (Even q)) (j : J) :=
      (((q j).v.l : ℤ)+δ A B C j).toNat
    let nH (A B : Finset (Odd q)) (C : Finset (Even q)) (b : J × Fin 3) : ℤ :=
      (![ ((q b.1).v.p : ℤ),((q b.1).v.q : ℤ),((q b.1).v.r : ℤ)] : Fin 3 → ℤ) b.2 -
        δ A B C b.1
    let sigma (A B : Finset (Odd q)) (C : Finset (Even q)) :=
      (d : ℝ)-∑ i, x i*(actualSignedRetainedOrders n (nV A B C) (nH A B C) i : ℝ)
    let H₀ (A B : Finset (Odd q)) (C : Finset (Even q)) :=
      dimensions u n q (orderAt q A B C) (d+1)
    let L (A B : Finset (Odd q)) (C : Finset (Even q)) :=
      jetLength (vector n (orderAt q A B C))
    let H₁ (A B : Finset (Odd q)) (C : Finset (Even q)) :=
      H₀ A B C+L A B C-tri (d+1)
    0 ≤ kappa x → (∀ j, 0 ≤ excess x j) →
    (kappa x+2*μ+3*ε ≤ (∑ j, excess x j) ∨
      ∃ h : J, kappa x+μ+6*ε < excess x h) →
    (∀ (A B : Finset (Odd q)) (C : Finset (Even q)), Disjoint A B →
      0 < H₀ A B C → 0 < H₁ A B C →
      0 ≤ sigma A B C ∧ sigma A B C < kappa x+ε ∧
      2*(H₀ A B C : ℝ)/R ≤ sigma A B C+μ+ε ∧
      2*(H₁ A B C : ℝ)/R ≤ kappa x-sigma A B C+μ+ε ∧
      ((2*H₀ A B C+L A B C-tri (d+1) : ℕ) : ℝ)/R ≤ kappa x/2+μ+ε) →
    PolynomialTest u n q d := by
  classical
  intro x δ nV nH sigma H₀ L H₁ hκ hEach hMargin hBound
  by_contra hBad
  obtain ⟨X,Y,S,T,hXY,_hFailure,hMinus,hPlus,hSpare,hM₀,hM₁,hP₀,hP₁,hParity⟩ :=
    actual_polynomial_test_failure_two_special_excess u n q d R hR hHeights hBad
  obtain ⟨hSm₀,hSm₁,hBM₀,_hBM₁,hDm⟩ :=
    hBound X ∅ S (Finset.disjoint_empty_right _) hM₀ hM₁
  obtain ⟨hSp₀,hSp₁,_hBP₀,hBP₁,hDp⟩ :=
    hBound ∅ Y T (Finset.disjoint_empty_left _) hP₀ hP₁
  let Z := Finset.univ \ (X ∪ Y)
  let Δm := 2*H₀ X ∅ S+L X ∅ S-tri (d+1)
  let Δp := 2*H₀ ∅ Y T+L ∅ Y T-tri (d+1)
  change R*((∑ j, excess x j)+(∑ j ∈ Z, excess x j.val)) <
    (Δm : ℝ)+(Δp : ℝ)+14*(Fintype.card J : ℝ) at hParity
  change (Δm : ℝ)/R ≤ kappa x/2+μ+ε at hDm
  change (Δp : ℝ)/R ≤ kappa x/2+μ+ε at hDp
  have hP := (div_lt_div_iff_of_pos_right hR).mpr hParity
  rw [mul_div_cancel_left₀ _ hR.ne',add_div,add_div] at hP
  have hSum : (∑ j, excess x j)+(∑ j ∈ Z, excess x j.val) < kappa x+2*μ+3*ε := by
    linarith only [hP,hDm,hDp,hErr]
  have hZ₀ : 0 ≤ ∑ j ∈ Z, excess x j.val := Finset.sum_nonneg fun j _ => hEach j.val
  have hMaxCase : ∃ h : J, kappa x+μ+6*ε < excess x h := by
    rcases hMargin with hs | hm
    · exfalso
      linarith only [hs,hSum,hZ₀]
    · exact hm
  obtain ⟨h,hMax⟩ := hMaxCase
  have hSumH : excess x h ≤ ∑ j, excess x j :=
    Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => hEach j) (Finset.mem_univ h)
  have hHeight : R*excess x h ≤ ((q h).v.core.h : ℝ)+4 := by
    have hh := actual_original_transformed_height_error n q R hR h
    change |((q h).v.core.h : ℝ)-R*excess x h| ≤ 4 at hh
    linarith only [(abs_le.mp hh).1]
  have hEvenDiv (he : (q h).v.core.even = true) (b : ℕ)
      (hb : (q h).v.core.b ≤ b) : excess x h ≤ 2*(b : ℝ)/R+ε := by
    have hh : ((q h).v.core.h : ℝ) = 2*((q h).v.core.b : ℝ) := by
      exact_mod_cast height_even (q h) he
    have hbR : ((q h).v.core.b : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hL : R*excess x h ≤ 2*(b : ℝ)+4 := by linarith only [hHeight,hh,hbR]
    have hD := div_le_div_of_nonneg_right hL hR.le
    rw [mul_div_cancel_left₀ _ hR.ne',add_div] at hD
    linarith only [hD,hFour]
  have hEvenδ (A B : Finset (Odd q)) (C : Finset (Even q)) (i : Even q) :
      δ A B C i.val = if i ∈ C then 1 else 0 := by
    simp only [δ,lowers,raises,excluded q i,occur,ite_false,false_or]
  have hOddM (i : Odd q) : δ X ∅ S i.val = if i ∈ X then 1 else 0 := by
    simp only [δ,lowers,raises,occur,excluded' q i,or_false,Finset.notMem_empty,ite_false]
  have hOddP (i : Odd q) : δ ∅ Y T i.val = if i ∈ Y then -1 else 0 := by
    simp only [δ,lowers,raises,occur,excluded' q i,or_false,Finset.notMem_empty,ite_false]
  have hδh : δ X ∅ S h-δ ∅ Y T h = 1 := by
    cases he : (q h).v.core.even with
    | false =>
      let i : Odd q := ⟨h,he,hHeights h he⟩
      have hnZ : i ∉ Z := by
        intro hZ
        have hh : excess x h ≤ ∑ j ∈ Z, excess x j.val :=
          Finset.single_le_sum (fun j _ => hEach j.val) hZ
        linarith only [hSum,hSumH,hh,hMax,hκ,hε]
      have hIn : i ∈ X ∪ Y := by
        by_contra hn
        exact hnZ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
      change δ X ∅ S i.val-δ ∅ Y T i.val = 1
      rw [hOddM i,hOddP i]
      rcases Finset.mem_union.mp hIn with hX|hY
      · have hnY : i ∉ Y := fun hy => Finset.disjoint_left.mp hXY hX hy
        norm_num [hX,hnY]
      · have hnX : i ∉ X := fun hx => Finset.disjoint_left.mp hXY hx hY
        norm_num [hnX,hY]
    | true =>
      let i : Even q := ⟨h,he⟩
      have hInS : i ∈ S := by
        by_contra hnS
        have hFee : (q h).v.core.b ≤ fee q S := by
          rw [pay_total]
          have hp : pay q S i ≤ ∑ j, pay q S j :=
            Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Even q))) =>
              Nat.zero_le (pay q S j)) (Finset.mem_univ i)
          have hi : pay q S i = (q h).v.core.b := ite_eq_right hnS
          rwa [hi] at hp
        have hRank : (q h).v.core.b ≤ H₀ X ∅ S := by
          change H₀ X ∅ S = best u n q d X ∅ + fee q S at hMinus
          omega
        have hh := hEvenDiv he (H₀ X ∅ S) hRank
        linarith only [hh,hBM₀,hSm₁,hMax,hε]
      have hnT : i ∉ T := by
        intro hT
        have hPos : 0 < defect u n q d Y := (Nat.zero_le _).trans_lt
          (hSpare.trans_le (min_le_right _ _))
        have hFee := (actual_original_special_maxima_exact_defect_sum u n q d X Y S T
          hHeights hMinus hPlus hPos hM₁ hP₁).2
        change H₁ ∅ Y T = defect u n q d Y + ∑ j ∈ T, ((q j.val).v.core.b+1) at hFee
        have hPart : (q h).v.core.b+1 ≤ ∑ j ∈ T, ((q j.val).v.core.b+1) :=
          Finset.single_le_sum (fun j _ => Nat.zero_le ((q j.val).v.core.b+1)) hT
        have hRank : (q h).v.core.b ≤ H₁ ∅ Y T := by omega
        have hh := hEvenDiv he (H₁ ∅ Y T) hRank
        linarith only [hh,hBP₁,hSp₀,hMax,hε]
      change δ X ∅ S i.val-δ ∅ Y T i.val = 1
      rw [hEvenδ X ∅ S i,hEvenδ ∅ Y T i]
      norm_num [hInS,hnT]
  have hδM₀ (j : J) : 0 ≤ δ X ∅ S j := by
    have hn : ¬ lowers q ∅ j := by
      rintro ⟨z,_⟩
      exact (Finset.notMem_empty _) z.property
    unfold δ
    rw [ite_eq_right hn]
    split_ifs <;> norm_num
  have hδP₁ (j : J) : δ ∅ Y T j ≤ 1 := by
    unfold δ
    split_ifs <;> norm_num
  have hδLo (j : J) : -1 ≤ (δ X ∅ S j : ℝ)-(δ ∅ Y T j : ℝ) := by
    have hm : (0 : ℝ) ≤ (δ X ∅ S j : ℝ) := by exact_mod_cast hδM₀ j
    have hp : (δ ∅ Y T j : ℝ) ≤ 1 := by exact_mod_cast hδP₁ j
    linarith only [hm,hp]
  have hδhR : (δ X ∅ S h : ℝ)-(δ ∅ Y T h : ℝ) = 1 := by exact_mod_cast hδh
  let f (j : J) := excess x j*((δ X ∅ S j : ℝ)-(δ ∅ Y T j : ℝ))
  have hf (j : J) : -(excess x j) ≤ f j := by
    rw [show -(excess x j) = excess x j*(-1) from by ring]
    exact mul_le_mul_of_nonneg_left (hδLo j) (hEach j)
  have hfH : f h = excess x h := by unfold f; rw [hδhR,mul_one]
  have hOther : -(∑ j ∈ (Finset.univ : Finset J).erase h, excess x j) ≤
      ∑ j ∈ (Finset.univ : Finset J).erase h, f j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => hf j
  have hEraseE := Finset.sum_erase_add Finset.univ (excess x) (Finset.mem_univ h)
  have hEraseF := Finset.sum_erase_add Finset.univ f (Finset.mem_univ h)
  have hLo : 2*excess x h-(∑ j, excess x j) ≤ ∑ j, f j := by
    linarith only [hOther,hEraseE,hEraseF,hfH]
  have hShiftM := actual_original_signed_modified_intersection_shift n q X ∅ S
    (Finset.disjoint_empty_right _) x
  have hShiftP := actual_original_signed_modified_intersection_shift n q ∅ Y T
    (Finset.disjoint_empty_left _) x
  change (∑ i, x i*(actualSignedRetainedOrders n (nV X ∅ S) (nH X ∅ S) i : ℝ))-
      (∑ i, x i*(vector n (plain q) i : ℝ)) = ∑ j, excess x j*(δ X ∅ S j : ℝ) at hShiftM
  change (∑ i, x i*(actualSignedRetainedOrders n (nV ∅ Y T) (nH ∅ Y T) i : ℝ))-
      (∑ i, x i*(vector n (plain q) i : ℝ)) = ∑ j, excess x j*(δ ∅ Y T j : ℝ) at hShiftP
  have hDiff : sigma ∅ Y T-sigma X ∅ S = ∑ j, f j := by
    unfold sigma f
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    linarith only [hShiftM,hShiftP]
  linarith only [hDiff,hLo,hSum,hZ₀,hMax,hSm₀,hSp₁,hε]

end
end EPI.Quartet.Criteria
