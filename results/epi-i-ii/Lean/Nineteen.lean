import EPIPaperICommonEqualMainTheorems093
import EPIPaperIIChordExplicitNineteen
import EPIPaperIITransportFixedBlowups

/-! Paper II, worked example following (4.1). Apply both proved ten-point estimates in Paper I,
before choosing the nineteen weights and the degree. All conclusions hold on the same blowup. -/
namespace BiranII.Chord
noncomputable section
set_option autoImplicit false
open BiranII.Transport
open EPI.Incidence.Coble.AlgebraicGerm.EqualRay (mixed_strip_093 strip_upper_093)
universe u
variable {K : Type u} [Field K] [CharZero K]

theorem nineteen_closed (K : Type u) [Field K] [CharZero K] :
    exactThroughout K (cap target 0.00000094868329) 1014539 ∧
    exactThroughout K (cap target 0.00013439679782) 5002017 :=
  ⟨nineteen_small (mixed_strip_093 .all) strip_upper_093,
   nineteen_large (mixed_strip_093 .large) strip_upper_093⟩

def InNineteen (q : Labels → ℕ) : Prop :=
  let R := radius (realOrders q)
  let h := radius (unitOrder (realOrders q) - target)
  (1014539 ≤ R ∧ h ≤ 0.00000094868329) ∨
  (5002017 ≤ R ∧ h ≤ 0.00013439679782)

theorem nineteen_marked {p : Labels → K × K} (hp : fullLocus p)
    (q : Labels → ℕ) (pos : ∀ i, 0 < q i) (h : InNineteen q) :
    ∀ D : ℕ, hZero p q D := by
  have u : unitOrder (realOrders q) ∈ positiveSphere Labels :=
    normalize_positive (fun i => by change 0 < (q i : ℝ); exact_mod_cast pos i)
  obtain ⟨A,B⟩ := nineteen_closed K
  rcases h with a|b
  · exact ((throughout_iff hp.2 _ _).mpr A) q pos a.1 ⟨u,a.2⟩
  · exact ((throughout_iff hp.2 _ _).mpr B) q pos b.1 ⟨u,b.2⟩

theorem nineteen_both_on_one_blowup (K : Type u) [Field K] [CharZero K] [Uncountable K] :
    ∃ p : Labels → K × K, fullLocus p ∧
      ∀ q : Labels → ℕ, (∀ i, 0 < q i) → InNineteen q → ∀ D : ℕ, hZero p q D := by
  obtain ⟨p,hp⟩ := choose_marking K Labels
  exact ⟨p,hp,nineteen_marked hp⟩

/-- Both sides of the inequality are integer-valued. The first subtraction is
truncated, since a negative residual already suffices before squaring. -/
def dotTest19 (A B V u b : ℕ) : Bool :=
  decide ((100*V*u^2 - (10*A^2+B^2)*b^2)^2 ≤ 10*(2*A*B*b^2)^2)

private theorem removeRoot19 (x y z : ℕ) :
    (x-y)^2 ≤ 10*z^2 ↔ (x:ℝ) ≤ y + Real.sqrt 10 * z := by
  by_cases h : y ≤ x
  · have e : 0 ≤ (x:ℝ)-y := sub_nonneg.mpr (by exact_mod_cast h)
    calc
      _ ↔ ((x-y:ℕ):ℝ)^2 ≤ 10*(z:ℝ)^2 := by exact_mod_cast Iff.rfl
      _ ↔ ((x:ℝ)-y)^2 ≤ (Real.sqrt 10 * (z:ℝ))^2 := by
        rw [Nat.cast_sub h,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
      _ ↔ _ := by rw [sq_le_sq₀ e (by positivity)]; constructor <;> intro w <;> linarith only [w]
  · have a : (x:ℝ) ≤ y := by exact_mod_cast le_of_not_ge h
    have c : 0 ≤ Real.sqrt 10 * (z:ℝ) := by positivity
    have b : x-y = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
    exact iff_of_true (by rw [b];simp) (by linarith only [a,c])

private theorem dotTest19_iff {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (w : ι → ℝ) (hw : radius w = 1) (p : 0 < radius (realOrders q))
    (A B : ℕ)
    (dot : 10*(∑ i,realOrders q i * w i) = Real.sqrt 10 * A + B)
    {h : ℝ} (hp : 0 ≤ h) {u b : ℕ} (bp : 0 < b)
    (hu : (u:ℝ) = b*(1-h^2/2)) :
    dotTest19 A B (∑ i,q i^2) u b = true ↔ radius (unitOrder (realOrders q)-w) ≤ h := by
  let V := ∑ i,q i^2
  let R := radius (realOrders q)
  have v : R^2 = (V:ℝ) := by
    simp only [R,V,radius_sq,realOrders,Nat.cast_sum,Nat.cast_pow]
  have E : (10*R*(u:ℝ))^2 = ((100*V*u^2:ℕ):ℝ) := by
    push_cast
    rw [mul_pow, mul_pow, v]
    ring
  have F : ((b:ℝ)*(Real.sqrt 10*A+B))^2 =
      (((10*A^2+B^2)*b^2:ℕ):ℝ) + Real.sqrt 10 * ((2*A*B*b^2:ℕ):ℝ) := by
    push_cast
    rw [mul_pow,add_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
    ring
  have G : (∑ i, unitOrder (realOrders q) i * w i) = (∑ i,realOrders q i*w i)/R := by
    rw [div_eq_mul_inv,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← div_eq_mul_inv]
    exact div_mul_eq_mul_div _ _ _
  have sf : 0 ≤ (b:ℝ) * (Real.sqrt 10*A+B) := by positivity
  have se : 0 ≤ 10*R*(u:ℝ) := by have : 0 < R := p; positivity
  have sb : 0 < (b:ℝ) := by positivity
  rw [dotTest19,decide_eq_true_eq,removeRoot19,← E,← F,sq_le_sq₀ se sf,
    ← sq_le_sq₀ (radius_nonneg _) hp,unit_diff (unit_order_norm _ p) hw,G]
  have norm : 2-2*((∑ i,realOrders q i*w i)/R) ≤ h^2 ↔
      (1-h^2/2)*R ≤ ∑ i,realOrders q i*w i := by
    rw [← le_div_iff₀ (show 0 < R from p)]
    constructor <;> intro k <;> linarith only [k]
  rw [norm,hu,← dot]
  constructor
  · intro e
    apply (mul_le_mul_iff_right₀ sb).mp
    linarith only [e]
  · intro e
    linarith only [mul_le_mul_of_nonneg_left e sb.le]

def firstNine (q : Labels → ℕ) := ∑ i : Fin 9, q (.inl i)
def lastTen (q : Labels → ℕ) := ∑ i : Fin 10, q (.inr i)

private theorem targetDot19 (q : Labels → ℕ) :
    10*(∑ i, realOrders q i * target i) =
      Real.sqrt 10 * firstNine q + lastTen q := by
  have e : 1 / EPI.Tail.r = Real.sqrt 10 / 10 := by
    unfold EPI.Tail.r
    rw [div_eq_div_iff (by positivity) (by norm_num), ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
    ring
  rw [firstNine,lastTen,Fintype.sum_sum_type,Nat.cast_sum,Nat.cast_sum,mul_add]
  congr 1
  · rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [target_left,e,realOrders]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [target_right,realOrders]
    ring

private theorem scale19_iff (q : Labels → ℕ) (j : ℕ) :
    j^2 ≤ ∑ i,q i^2 ↔ (j:ℝ) ≤ radius (realOrders q) := by
  rw [← sq_le_sq₀ (Nat.cast_nonneg _) (radius_nonneg _),radius_sq]
  simp only [realOrders]
  exact_mod_cast Iff.rfl

/-- Only the two block sums and the total sum of squares are needed. -/
def check19 (A B V : ℕ) : Bool :=
  let b : ℕ := 2*10^28
  (decide (1014539^2 ≤ V) && dotTest19 A B V (b-94868329^2) b) ||
  (decide (5002017^2 ≤ V) && dotTest19 A B V (b-13439679782^2) b)

theorem check19_iff (q : Labels → ℕ) (pos : ∀ i, 0 < q i) :
    check19 (firstNine q) (lastTen q) (∑ i,q i^2) = true ↔ InNineteen q := by
  have w : radius target = 1 :=
    (inserted_positive (center_mem (α:=Outer) (by simp [Outer]))
      EPI.Directional.equal_pos).2
  let b : ℕ := 2*10^28
  have p : 0 < b := by norm_num [b]
  have small := dotTest19_iff q target w (orders_radius q pos) _ _ (targetDot19 q)
    (h:=0.00000094868329) (by norm_num) (u:=b-94868329^2) p (by norm_num [b])
  have large := dotTest19_iff q target w (orders_radius q pos) _ _ (targetDot19 q)
    (h:=0.00013439679782) (by norm_num) (u:=b-13439679782^2) p (by norm_num [b])
  simp only [check19,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rw [scale19_iff,scale19_iff,small,large]
  norm_num [InNineteen]

theorem on_blowup_of_check19 {p : Labels → K × K} (hp : fullLocus p)
    (q : Labels → ℕ) (pos : ∀ i, 0 < q i)
    (ok : check19 (firstNine q) (lastTen q) (∑ i,q i^2) = true) :
    ∀ D : ℕ, hZero p q D :=
  nineteen_marked hp q pos ((check19_iff q pos).mp ok)

end
end BiranII.Chord
