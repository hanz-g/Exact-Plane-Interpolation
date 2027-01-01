import BiranIIOriginalPolynomialTestFailureTwoSpecialMaxima
import BiranIIOriginalSpecialMaximaExactDefectSum
import EPI.AsymptoticBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Paper II §11.3: exact finite excess of the original two special
maximizers under failure of (9.1). Both odd chambers keep their actual
height inequality; no false odd-height equality or clipped divisor
pairing is used. The original marked polynomial witnesses are preserved.
The actual degree/moving-part estimates are separate consumers. -/
namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open EPI.Collision EPIShared.ActualAtSitesMatrix EPI.Quartet.Asymptotic
open Module LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section

variable {K I J : Type*} [Field K]

theorem actual_original_transformed_height_error
    (n : J → ℕ) (q : I → Cluster K) (R : ℝ) (hR : 0 < R) (i : I) :
    let x := transform (ray R (totalWeight n q))
    |((q i).v.core.h : ℝ)-R*excess x i| ≤ 4 := by
  intro x
  have hCoord (k : Fin 4) :
      |(tuple (q i).orders k : ℝ)-R*x (.inr (i,k))| ≤ 1 := by
    have h := transform_error n q hR (.inr (i,k))
    change |(tuple (q i).orders k : ℝ)/R-x (.inr (i,k))| ≤ 1/R at h
    rw [show (tuple (q i).orders k : ℝ)/R-x (.inr (i,k)) =
      ((tuple (q i).orders k : ℝ)-R*x (.inr (i,k)))/R from by
        field_simp [hR.ne'],abs_div,abs_of_pos hR,div_le_div_iff_of_pos_right hR] at h
    exact h
  have h0 : |((q i).orders.l : ℝ)-R*x (.inr (i,0))| ≤ 1 := hCoord 0
  have h1 : |((q i).orders.p : ℝ)-R*x (.inr (i,1))| ≤ 1 := hCoord 1
  have h2 : |((q i).orders.q : ℝ)-R*x (.inr (i,2))| ≤ 1 := hCoord 2
  have h3 : |((q i).orders.r : ℝ)-R*x (.inr (i,3))| ≤ 1 := hCoord 3
  have hL : ((q i).orders.l : ℝ) = ((q i).v.core.h : ℝ) +
      (((q i).orders.p : ℝ)+(q i).orders.q+(q i).orders.r) := by
    have h := central (q i)
    unfold near at h
    exact_mod_cast h
  obtain ⟨a0,b0⟩ := abs_le.mp h0
  obtain ⟨a1,b1⟩ := abs_le.mp h1
  obtain ⟨a2,b2⟩ := abs_le.mp h2
  obtain ⟨a3,b3⟩ := abs_le.mp h3
  unfold excess spread
  exact abs_le.mpr ⟨by linarith only [hL,a0,b1,b2,b3],
    by linarith only [hL,b0,a1,a2,a3]⟩

variable [CharZero K] [Fintype I] [Fintype J] [DecidableEq I]

private theorem original_special_maxima_height_sum
    (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (d : ℕ)
    (X Y : Finset (Odd q)) (S T : Finset (Even q))
    (hHeights : Heights q) (hXY : Disjoint X Y)
    (hMinus : dimensions u n q (minus q X S) (d+1) =
      best u n q d X ∅ + fee q S)
    (hPlus : dimensions u n q (plus q Y T) (d+1) =
      best u n q d ∅ Y + fee q T)
    (hSpare : spare (capacity q) X Y < min (best u n q d X ∅) (defect u n q d Y))
    (hSpecialMinus : 0 < dimensions u n q (minus q X S) (d+1) +
      jetLength (vector n (minus q X S)) - tri (d+1))
    (hSpecialPlus : 0 < dimensions u n q (plus q Y T) (d+1) +
      jetLength (vector n (plus q Y T)) - tri (d+1)) :
    let Z := Finset.univ \ (X ∪ Y)
    let Δm := 2*dimensions u n q (minus q X S) (d+1) +
      jetLength (vector n (minus q X S)) - tri (d+1)
    let Δp := 2*dimensions u n q (plus q Y T) (d+1) +
      jetLength (vector n (plus q Y T)) - tri (d+1)
    (∑ i, (q i).v.core.h) + (∑ i ∈ Z, (q i.val).v.core.h) <
      Δm+Δp+6*Fintype.card I := by
  classical
  intro Z Δm Δp
  let H (i : I) := (q i).v.core.h
  have hK : spare (capacity q) X Y < best u n q d X ∅ :=
    hSpare.trans_le (min_le_left _ _)
  have hZdef : spare (capacity q) X Y < defect u n q d Y :=
    hSpare.trans_le (min_le_right _ _)
  have hPos : 0 < defect u n q d Y := (Nat.zero_le _).trans_lt hZdef
  have hDef := (actual_original_special_maxima_exact_defect_sum u n q d X Y S T
    hHeights hMinus hPlus hPos hSpecialMinus hSpecialPlus).1
  change 2*(best u n q d X ∅ + defect u n q d Y) +
    2*(∑ i : Even q, (q i.val).v.core.b) +
    (∑ i ∈ X, (H i.val+1)) + inserted q Y + S.card + T.card = Δm+Δp at hDef
  have hPartition := partition q hHeights H
  have hEven : (∑ i : Even q, H i.val) = 2*(∑ i : Even q, (q i.val).v.core.b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => height_even (q i.val) i.property
  have hOdd : (∑ i : Odd q, H i.val) =
      (∑ i ∈ X, H i.val)+(∑ i ∈ Y, H i.val)+(∑ i ∈ Z, H i.val) := by
    have h := Finset.sum_sdiff (f := fun i : Odd q => H i.val) (Finset.subset_univ (X ∪ Y))
    change (∑ i ∈ Z, H i.val)+(∑ i ∈ (X ∪ Y), H i.val) = _ at h
    rw [Finset.sum_union hXY] at h
    omega
  have hX : (∑ i ∈ X, H i.val) ≤ ∑ i ∈ X, (H i.val+1) :=
    Finset.sum_le_sum fun _ _ => Nat.le_succ _
  have hYeq : inserted q Y = ∑ i ∈ Y, (H i.val-3) :=
    Finset.sum_attach Y (fun i => H i.val-3)
  have hY : (∑ i ∈ Y, H i.val) ≤ inserted q Y + 3*Y.card := by
    calc
      _ ≤ ∑ i ∈ Y, ((H i.val-3)+3) :=
        Finset.sum_le_sum fun i _ => by omega
      _ = _ := by
        rw [Finset.sum_add_distrib,← hYeq]
        simp [Nat.mul_comm]
  have hZ : (∑ i ∈ Z, H i.val) ≤ 2*spare (capacity q) X Y+3*Z.card := by
    calc
      _ ≤ ∑ i ∈ Z, (2*capacity q i+3) :=
        Finset.sum_le_sum fun i _ => height_odd (q i.val) i.property.2
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        change 2*spare (capacity q) X Y+(∑ _i ∈ Z, (3 : ℕ)) = _
        simp [Nat.mul_comm]
  have hCard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (X ∪ Y))
  change Z.card+(X ∪ Y).card = (Finset.univ : Finset (Odd q)).card at hCard
  rw [Finset.card_univ] at hCard
  have hCardY : Y.card ≤ (X ∪ Y).card :=
    Finset.card_le_card Finset.subset_union_right
  have hCardOdd : Fintype.card (Odd q) ≤ Fintype.card I :=
    Fintype.card_le_of_injective _ (Subtype.val_injective (p := _))
  change (∑ i, H i)+(∑ i ∈ Z, H i.val) < Δm+Δp+6*Fintype.card I
  omega

theorem actual_polynomial_test_failure_two_special_excess
    (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (d : ℕ)
    (R : ℝ) (hR : 0 < R) (hHeights : Heights q) (hFail : ¬ PolynomialTest u n q d) :
    let x := transform (ray R (totalWeight n q))
    ∃ (X Y : Finset (Odd q)) (S T : Finset (Even q)),
      Disjoint X Y ∧
      max (originalK u n q d) (originalZ u n q d) + spare (capacity q) X Y <
        best u n q d X ∅ + defect u n q d Y ∧
      dimensions u n q (minus q X S) (d+1) =
        best u n q d X ∅ + fee q S ∧
      dimensions u n q (plus q Y T) (d+1) =
        best u n q d ∅ Y + fee q T ∧
      spare (capacity q) X Y < min (best u n q d X ∅) (defect u n q d Y) ∧
      0 < dimensions u n q (minus q X S) (d+1) ∧
      0 < dimensions u n q (minus q X S) (d+1) +
        jetLength (vector n (minus q X S)) - tri (d+1) ∧
      0 < dimensions u n q (plus q Y T) (d+1) ∧
      0 < dimensions u n q (plus q Y T) (d+1) +
        jetLength (vector n (plus q Y T)) - tri (d+1) ∧
      let Z := Finset.univ \ (X ∪ Y)
      let Δm := 2*dimensions u n q (minus q X S) (d+1) +
        jetLength (vector n (minus q X S)) - tri (d+1)
      let Δp := 2*dimensions u n q (plus q Y T) (d+1) +
        jetLength (vector n (plus q Y T)) - tri (d+1)
      R*((∑ i, excess x i)+(∑ i ∈ Z, excess x i.val)) <
        (Δm : ℝ)+(Δp : ℝ)+14*(Fintype.card I : ℝ) := by
  classical
  intro x
  obtain ⟨X,Y,S,T,hXY,hBad,hMinus,hPlus,hSpare,hM₀,hM₁,hP₀,hP₁⟩ :=
    actual_polynomial_test_failure_two_special_maxima u n q d hHeights hFail
  refine ⟨X,Y,S,T,hXY,hBad,hMinus,hPlus,hSpare,hM₀,hM₁,hP₀,hP₁,?_⟩
  intro Z Δm Δp
  let H (i : I) := (q i).v.core.h
  have hNat := original_special_maxima_height_sum u n q d X Y S T
    hHeights hXY hMinus hPlus hSpare hM₁ hP₁
  change (∑ i, H i)+(∑ i ∈ Z, H i.val) < Δm+Δp+6*Fintype.card I at hNat
  have hReal : ((∑ i, H i : ℕ) : ℝ)+((∑ i ∈ Z, H i.val : ℕ) : ℝ) <
      (Δm : ℝ)+(Δp : ℝ)+6*(Fintype.card I : ℝ) := by exact_mod_cast hNat
  have hPoint (i : I) : R*excess x i ≤ (H i : ℝ)+4 := by
    have h := actual_original_transformed_height_error n q R hR i
    change |(H i : ℝ)-R*excess x i| ≤ 4 at h
    linarith only [(abs_le.mp h).1]
  have hAll : R*(∑ i, excess x i) ≤ ((∑ i, H i : ℕ) : ℝ)+4*(Fintype.card I : ℝ) := by
    rw [Finset.mul_sum,Nat.cast_sum]
    calc
      _ ≤ ∑ i, ((H i : ℝ)+4) := Finset.sum_le_sum fun i _ => hPoint i
      _ = _ := by simp [Finset.sum_add_distrib,nsmul_eq_mul,mul_comm]
  have hLeft : R*(∑ i ∈ Z, excess x i.val) ≤
      ((∑ i ∈ Z, H i.val : ℕ) : ℝ)+4*(Z.card : ℝ) := by
    rw [Finset.mul_sum,Nat.cast_sum]
    calc
      _ ≤ ∑ i ∈ Z, ((H i.val : ℝ)+4) := Finset.sum_le_sum fun i _ => hPoint i.val
      _ = _ := by simp [Finset.sum_add_distrib,nsmul_eq_mul,mul_comm]
  have hCardN : Z.card ≤ Fintype.card I := by
    calc
      _ ≤ (Finset.univ : Finset (Odd q)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Odd q) := Finset.card_univ
      _ ≤ Fintype.card I := Fintype.card_le_of_injective _ (Subtype.val_injective (p := _))
  have hCardR : (Z.card : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hCardN
  linarith only [hReal,hAll,hLeft,hCardR]

end
end EPI.Quartet.Criteria
