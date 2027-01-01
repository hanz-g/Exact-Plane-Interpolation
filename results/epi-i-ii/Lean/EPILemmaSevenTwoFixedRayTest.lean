import EPI.EvenChoice
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The actual fixed ordered ray test for Lemma 7.2. The test polynomial
is the discriminant times three diagonal and three mixed bilinear
evaluations. No ray can change with the pencil. -/
namespace EPI.Quartet.SplitPencil.FixedRayOpen
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module Filter EPI.Leading EPI.Matching EPI.Polar EPI.Quartet.Conic
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] [CharZero K]

/-- The polynomial entries are written over any commutative ring. -/
def pairValue {T : Type*} [CommRing T] (A B : T) (d e : T × T) : T :=
  d.1*e.1 - B*(d.1*e.2+d.2*e.1) + A*d.2*e.2

def test {T : Type*} [CommRing T] (r : Fin 3 → T × T) (A B : T) : T :=
  (B^2-A) * (pairValue A B (r 0) (r 0) *
    (pairValue A B (r 1) (r 1) *
    (pairValue A B (r 2) (r 2) *
    (pairValue A B (r 0) (r 1) *
    (pairValue A B (r 0) (r 2) * pairValue A B (r 1) (r 2))))))

def axisValue (p : K) (d : K × K) : K := d.1-p*d.2

omit [CharZero K] in
theorem axisValue_width (p : K) (d : K × K) :
    width p 0 d = axisValue p d := by simp [width, xcoord, axisValue]

theorem pairValue_split (p q : K) (d e : K × K) :
    (2:K)*pairValue (p*q) ((p+q)/2) d e =
      axisValue p d * axisValue q e + axisValue q d * axisValue p e := by
  unfold pairValue axisValue
  field_simp
  ring

theorem pairValue_diagonal (p q : K) (d : K × K) :
    pairValue (p*q) ((p+q)/2) d d = axisValue p d * axisValue q d := by
  unfold pairValue axisValue
  field_simp
  ring

omit [CharZero K] in
private theorem component_nonzero
    {r : Fin 3 → K × K} {A B : K} (h : test r A B ≠ 0) :
    B^2-A ≠ 0 ∧ (∀ i, pairValue A B (r i) (r i) ≠ 0) ∧
    pairValue A B (r 0) (r 1) ≠ 0 ∧ pairValue A B (r 0) (r 2) ≠ 0 ∧
    pairValue A B (r 1) (r 2) ≠ 0 := by
  simp only [test, mul_ne_zero_iff] at h
  obtain ⟨hD,h₀,h₁,h₂,h₀₁,h₀₂,h₁₂⟩ := h
  refine ⟨hD, ?_, h₀₁, h₀₂, h₁₂⟩
  intro i
  fin_cases i <;> assumption

/-- The seven-factor polynomial is nonzero at an actual K-valued
coordinate pair for every fixed ordered triple of nonzero rays. -/
theorem test_nonempty (r : Fin 3 → K × K) (hn : ∀ i, r i ≠ 0) :
    ∃ A B : K, test r A B ≠ 0 := by
  have h (i : Fin 3) : ∀ᶠ p : K in cofinite,
      axisValue p (r i) ≠ 0 := by
    filter_upwards [take_slope (a := 0) (b := r i) (Ne.symm (hn i))] with p hp
    rw [← axisValue_width]
    exact hp.nonzero
  have ht : ∀ᶠ p : K in cofinite, ∀ i, axisValue p (r i) ≠ 0 := by
    filter_upwards [h 0, h 1, h 2] with p hp₀ hp₁ hp₂
    intro i
    fin_cases i <;> assumption
  obtain ⟨p,hp⟩ := ht.exists
  have reg (d : K × K) : Regular (fun t : K => axisValue (p+t) d) := by
    unfold axisValue
    simpa only [sub_eq_add_neg] using
      (regular_const d.1).add ((((regular_const p).add (param K)).mul (regular_const d.2)).neg)
  have hav (i j : Fin 3) : ∀ᶠ t : K in cofinite,
      axisValue p (r i) * axisValue (p+t) (r j) +
      axisValue (p+t) (r i) * axisValue p (r j) ≠ 0 := by
    apply (((regular_const (axisValue p (r i))).mul (reg (r j))).add
      ((reg (r i)).mul (regular_const (axisValue p (r j))))).nonzero
    simp only [add_zero, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (hp i) (hp j))
  have ht0 : ∀ᶠ t : K in cofinite, t ≠ 0 :=
    (Set.finite_singleton 0).compl_mem_cofinite
  have he : ∀ᶠ t : K in cofinite, t ≠ 0 ∧
      (∀ i, axisValue p (r i)*axisValue (p+t) (r i) +
        axisValue (p+t) (r i)*axisValue p (r i) ≠ 0) ∧
      (axisValue p (r 0)*axisValue (p+t) (r 1) +
        axisValue (p+t) (r 0)*axisValue p (r 1) ≠ 0) ∧
      (axisValue p (r 0)*axisValue (p+t) (r 2) +
        axisValue (p+t) (r 0)*axisValue p (r 2) ≠ 0) ∧
      (axisValue p (r 1)*axisValue (p+t) (r 2) +
        axisValue (p+t) (r 1)*axisValue p (r 2) ≠ 0) := by
    filter_upwards [ht0,hav 0 0,hav 1 1,hav 2 2,hav 0 1,hav 0 2,hav 1 2] with
      t h0 h00 h11 h22 h01 h02 h12
    refine ⟨h0, ?_, h01, h02, h12⟩
    intro i
    fin_cases i <;> assumption
  obtain ⟨t,ht,hd,h01,h02,h12⟩ := he.exists
  let q := p+t
  let A := p*q
  let B := (p+q)/2
  have hpq : p ≠ q := by
    intro e
    have hzero : t = 0 := by
      dsimp only [q] at e
      linear_combination -e
    exact ht hzero
  have hDisc : B^2-A ≠ 0 := by
    have e : (4:K)*(B^2-A) = (p-q)^2 := by
      dsimp only [A,B]
      field_simp
      ring
    intro z
    rw [z,mul_zero] at e
    exact pow_ne_zero 2 (sub_ne_zero.mpr hpq) e.symm
  have pf (i j : Fin 3)
      (h : axisValue p (r i)*axisValue q (r j) +
        axisValue q (r i)*axisValue p (r j) ≠ 0) :
      pairValue A B (r i) (r j) ≠ 0 := by
    intro z
    apply h
    rw [← pairValue_split p q (r i) (r j)]
    change (2:K)*pairValue A B (r i) (r j) = 0
    rw [z,mul_zero]
  refine ⟨A,B,?_⟩
  exact mul_ne_zero hDisc (mul_ne_zero (pf 0 0 (hd 0))
    (mul_ne_zero (pf 1 1 (hd 1)) (mul_ne_zero (pf 2 2 (hd 2))
      (mul_ne_zero (pf 0 1 h01) (mul_ne_zero (pf 0 2 h02) (pf 1 2 h12))))))

/-- Every point in the test open is realizable by the actual geometric
quartet, in precisely the original ordered ray directions. The two
included independent squares are the roots of its dual chart equation. -/
theorem realization_of_test [IsAlgClosed K] (v : Diagram) (r : Fin 3 → K × K)
    (hDistinct : ∀ i j : Fin 3, i ≠ j → area 0 (r i) (r j) ≠ 0)
    (A B : K) (h : test r A B ≠ 0) :
    ∃ p q : K, p ≠ q ∧ p*q = A ∧ (p+q)/2 = B ∧
      ∃ a b c d : K × K, General a b c d ∧
        Directions v p (slope p 0 (r 0)) (slope p 0 (r 1)) (slope p 0 (r 2)) a b c d ∧
        (∀ i : Fin 3, Along p (slope p 0 (r i)) 0 (r i)) ∧
        axis p ^ 2 ∈ W a b c d ∧ axis q ^ 2 ∈ W a b c d := by
  have hc := component_nonzero h
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (B^2-A) (by decide : 0 < 2)
  let p := B+s
  let q := B-s
  have hs0 : s ≠ 0 := by
    intro z
    exact hc.1 (by simpa [z] using hs.symm)
  have hpq : p ≠ q := by
    intro e
    have hh : (2:K)*s = 0 := by
      dsimp only [p,q] at e
      linear_combination e
    exact mul_ne_zero two_ne_zero hs0 hh
  have hA : p*q = A := by
    dsimp only [p,q]
    linear_combination -hs
  have hB : (p+q)/2 = B := by
    dsimp only [p,q]
    field_simp
    ring
  have hdiag (i : Fin 3) : axisValue p (r i) ≠ 0 ∧ axisValue q (r i) ≠ 0 := by
    have he := hc.2.1 i
    rw [← hA, ← hB, pairValue_diagonal] at he
    exact mul_ne_zero_iff.mp he
  let x (i : Fin 3) := slope p 0 (r i)
  have along (i : Fin 3) : Along p (x i) 0 (r i) := by
    have hn : width p 0 (r i) ≠ 0 := by rw [axisValue_width]; exact (hdiag i).1
    exact ⟨hn, (mul_div_cancel₀ _ hn).symm⟩
  have hne (i j : Fin 3) (e : i ≠ j) : x i ≠ x j :=
    (along i).different (along j) (hDistinct i j e)
  let y (i : Fin 3) := 1+(p-q)*x i
  have hread (i : Fin 3) : y i * axisValue p (r i) = axisValue q (r i) := by
    have he := (along i).equation
    rw [axisValue_width] at he
    change (r i).2 - (0 : K) = axisValue p (r i) * x i at he
    rw [sub_zero] at he
    change (1+(p-q)*x i)*axisValue p (r i) = axisValue q (r i)
    calc
      _ = axisValue p (r i)+(p-q)*(axisValue p (r i)*x i) := by ring
      _ = axisValue q (r i) := by rw [← he]; unfold axisValue; ring
  have hsum (i j : Fin 3) (hij : pairValue A B (r i) (r j) ≠ 0) :
      y i + y j ≠ 0 := by
    have he : axisValue p (r i)*axisValue p (r j)*(y i+y j) =
        (2:K)*pairValue A B (r i) (r j) := by
      rw [← hA, ← hB, pairValue_split, ← hread i, ← hread j]
      ring
    intro hz
    rw [hz,mul_zero] at he
    exact mul_ne_zero two_ne_zero hij he.symm
  have valid : Valid (y 0) (y 1) (y 2) := by
    refine ⟨move_ne 1 (sub_ne_zero.mpr hpq) (hne 0 1 (by decide)),
      move_ne 1 (sub_ne_zero.mpr hpq) (hne 0 2 (by decide)),
      move_ne 1 (sub_ne_zero.mpr hpq) (hne 1 2 (by decide)),
      hsum 0 1 hc.2.2.1, hsum 0 2 hc.2.2.2.1, hsum 1 2 hc.2.2.2.2⟩
  obtain ⟨a,b,c,d,hG,hDir,hS⟩ := prescribe v p (sub_ne_zero.mpr hpq) valid
  have hsecond : second p 1 (p-q) = axis q := by
    unfold second axis
    rw [map_one,one_mul,map_sub]
    ring
  have hqW := hS.2
  rw [hsecond] at hqW
  exact ⟨p,q,hpq,hA,hB,a,b,c,d,hG,hDir,along,hS.1,hqW⟩

end
end EPI.Quartet.SplitPencil.FixedRayOpen
