import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The scalar endpoint step in printed Lemma 10.4, with affine
ruled Euler characteristic and integer cutoffs. Its input will be
the actual native line family, not a replacement for the geometric
nef, vanishing or convexity proofs. No plane triangular Euler
function is used. -/
namespace BiranII.RuledEndpointEstimate
set_option autoImplicit false
noncomputable section

private theorem convex_nat_endpoint_aux (N : ℕ) :
    ∀ (g : ℕ → ℝ), (∀ i, 2*g (i+1) ≤ g i+g (i+2)) →
      ∀ n, n ≤ N → g n ≤ max (g 0) (g N) := by
  induction N with
  | zero =>
    intro g _hg n hn
    have he : n = 0 := by omega
    subst n
    exact le_max_left _ _
  | succ N ih =>
    intro g hg n hn
    by_cases hn₀ : n = 0
    · subst n
      exact le_max_left _ _
    by_cases hStep : g 1 ≤ g 0
    · let q : ℕ → ℝ := fun i => g (i+1)
      have hq : ∀ i, 2*q (i+1) ≤ q i+q (i+2) := by
        intro i
        change 2*g (i+1+1) ≤ g (i+1)+g (i+2+1)
        rw [show i+2+1 = i+1+2 by omega]
        exact hg (i+1)
      have hn' : n-1 ≤ N := by omega
      have hh := ih q hq (n-1) hn'
      change g (n-1+1) ≤ max (g 1) (g (N+1)) at hh
      rw [show n-1+1 = n by omega] at hh
      exact hh.trans (max_le_max hStep le_rfl)
    · have hMon : Monotone g := monotone_nat_of_le_succ (by
        intro i
        induction i with
        | zero => exact le_of_lt (lt_of_not_ge hStep)
        | succ i hi =>
          change g (i+1) ≤ g (i+2)
          linarith [hg i])
      exact (hMon hn).trans (le_max_right _ _)

theorem discrete_convex_int_endpoint (F : ℤ → ℝ)
    (h : ∀ y, 2*F (y+1) ≤ F y + F (y+2))
    (a b n : ℤ) (ha : a ≤ n) (hb : n ≤ b) :
    F n ≤ max (F a) (F b) := by
  let N : ℕ := (b-a).toNat
  let j : ℕ := (n-a).toNat
  have hN : (N : ℤ) = b-a := Int.toNat_of_nonneg (by omega)
  have hj : (j : ℤ) = n-a := Int.toNat_of_nonneg (by omega)
  have hjN : j ≤ N := by omega
  let g : ℕ → ℝ := fun i => F (a+(i:ℤ))
  have hg : ∀ i, 2*g (i+1) ≤ g i+g (i+2) := by
    intro i
    dsimp only [g]
    push_cast
    simpa only [add_assoc] using h (a+(i:ℤ))
  have hh := convex_nat_endpoint_aux N g hg j hjN
  change F (a+(j:ℤ)) ≤ max (F (a+0)) (F (a+(N:ℤ))) at hh
  rw [hj,hN,show a+(n-a) = n by omega,show a+(b-a) = b by omega] at hh
  simpa only [add_zero] using hh

def ruledEuler (X h A T : ℝ) (Y : ℤ) : ℝ :=
  (X+1)*((Y:ℝ)+1-h*X/2)-(A+T)/2
def ruledLower (X h A : ℝ) : ℝ :=
  h*X/2+A/(2*X)
def ruledUpper (X h A T p : ℝ) : ℝ :=
  h*X/2+(A+2*T+p)/(2*(X+2))-2

theorem ruled_endpoint_estimate
    (H : ℤ → ℕ) (X h A T p : ℝ) (hX : 0 < X)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hp : 0 ≤ p)
    (hConv : ∀ y, 2*H (y+1) ≤ H y+H (y+2))
    (hEmpty : ∀ y, y ≤ ⌈ruledLower X h A⌉-1 → H y = 0)
    (hRegular : ∀ y, ⌊ruledUpper X h A T p⌋+1 ≤ y →
      (H y : ℝ) = ruledEuler X h A T y)
    (Y : ℤ) (hPos : 0 < H Y) (hSpecial : ruledEuler X h A T Y < (H Y:ℝ)) :
    2*(H Y:ℝ)-ruledEuler X h A T Y ≤
        max (T/2-A/(2*X)) ((T+p)/2-(A+2*T+p)/(2*(X+2))) ∧
      max (T/2-A/(2*X)) ((T+p)/2-(A+2*T+p)/(2*(X+2))) ≤
        (T+p)/2-A/(2*(X+2)) := by
  let y₀ : ℤ := ⌈ruledLower X h A⌉-1
  let y₁ : ℤ := ⌊ruledUpper X h A T p⌋+1
  let χ := ruledEuler X h A T
  let E : ℤ → ℝ := fun y => 2*(H y:ℝ)-χ y
  have hχ : ∀ y, 2*χ (y+1) = χ y+χ (y+2) := by
    intro y
    dsimp only [χ,ruledEuler]
    push_cast
    ring
  have hE : ∀ y, 2*E (y+1) ≤ E y+E (y+2) := by
    intro y
    have hc : (2:ℝ)*(H (y+1):ℝ) ≤ (H y:ℝ)+(H (y+2):ℝ) := by
      exact_mod_cast hConv y
    dsimp only [E]
    linarith [hχ y]
  have ha : y₀ ≤ Y := by
    by_contra! hy
    exact (Nat.ne_of_gt hPos) (hEmpty Y hy.le)
  have hb : Y ≤ y₁ := by
    by_contra! hy
    have hh := hRegular Y hy.le
    rw [hh] at hSpecial
    exact (lt_irrefl _) hSpecial
  have h0 : E y₀ = -χ y₀ := by
    have hh : H y₀ = 0 := hEmpty y₀ le_rfl
    dsimp only [E]
    rw [hh]
    norm_num
  have h1 : E y₁ = χ y₁ := by
    have hh : (H y₁:ℝ) = χ y₁ := hRegular y₁ le_rfl
    dsimp only [E]
    rw [hh]
    ring
  have hFloor0 : A/(2*X) ≤ (y₀:ℝ)+1-h*X/2 := by
    have hh := Int.le_ceil (ruledLower X h A)
    dsimp only [ruledLower] at hh
    dsimp only [y₀,ruledLower]
    push_cast
    linarith only [hh]
  have hFloor1 : (y₁:ℝ)+1-h*X/2 ≤ (A+2*T+p)/(2*(X+2)) := by
    have hh := Int.floor_le (ruledUpper X h A T p)
    dsimp only [ruledUpper] at hh
    dsimp only [y₁,ruledUpper]
    push_cast
    linarith only [hh]
  have hX1 : 0 ≤ X+1 := by linarith
  have hX2 : 0 < X+2 := by linarith
  have hMul0 := mul_le_mul_of_nonneg_left hFloor0 hX1
  have hMul1 := mul_le_mul_of_nonneg_left hFloor1 hX1
  have hId0 : (X+1)*(A/(2*X))-(A+T)/2 = A/(2*X)-T/2 := by
    field_simp [ne_of_gt hX]
    ring
  have hId1 : (X+1)*((A+2*T+p)/(2*(X+2)))-(A+T)/2 =
      T/2+p/2-(A+2*T+p)/(2*(X+2)) := by
    field_simp [ne_of_gt hX2]
    ring
  have hBound0 : E y₀ ≤ T/2-A/(2*X) := by
    rw [h0]
    dsimp only [χ,ruledEuler]
    linarith
  have hBound1 : E y₁ ≤ (T+p)/2-(A+2*T+p)/(2*(X+2)) := by
    rw [h1]
    dsimp only [χ,ruledEuler]
    linarith
  have hMiddle := discrete_convex_int_endpoint E hE y₀ y₁ Y ha hb
  have hComp0 : A/(2*(X+2)) ≤ A/(2*X) :=
    div_le_div_of_nonneg_left hA (by positivity) (by linarith)
  have hComp1 : A/(2*(X+2)) ≤ (A+2*T+p)/(2*(X+2)) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact ⟨hMiddle.trans (max_le_max hBound0 hBound1),max_le
    (by linarith) (by linarith)⟩

end
end BiranII.RuledEndpointEstimate
