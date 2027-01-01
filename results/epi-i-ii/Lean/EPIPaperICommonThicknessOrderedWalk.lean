import EPIPaperICommonThicknessOppositeEnd

/-! I, §7.1. Concave integer sequences and bounded orders on the two-pointed components. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. Concavity, first order one and the terminal zero determine every order in the chain. -/
variable {a : ℕ → ℕ} {n : ℕ}

/-- After the first transverse zero, every forward difference is at most one. -/
theorem rising_bound (h₀ : a 0 = 0) (h₁ : a 1 ≤ 1)
    (h : ∀ i, i+1 < n → a i + a (i+2) ≤ 2 * a (i+1)) :
    ∀ i ≤ n, a i ≤ i := by
  have step (i : ℕ) (v : i < n) : a (i+1) ≤ a i + 1 := by
    induction i with
    | zero => simpa only [h₀,Nat.zero_add] using h₁
    | succ i ih =>
      change a (i+2) ≤ a (i+1) + 1
      have hv := h i v
      have := ih (by omega)
      omega
  intro i hi
  induction i with
  | zero => omega
  | succ i ih => exact (step i hi).trans (Nat.succ_le_succ (ih (by omega)))

/-- The positive final difference propagates backwards by the same inequality. -/
theorem rising_exact (h₀ : a 0 = 0) (h₁ : a 1 ≤ 1)
    (h : ∀ i, i+1 < n → a i + a (i+2) ≤ 2 * a (i+1))
    (w : a (n-1) < a n) : ∀ i ≤ n, a i = i := by
  have step (i : ℕ) (v : i ≤ n) (z : 0 < i) : a (i-1) < a i := by
    refine Nat.decreasingInduction' (motive:=fun j => a (j-1) < a j) ?_ v w
    rintro (_|j) t l ih
    · omega
    change a j < a (j+1)
    change a (j+1) < a (j+2) at ih
    have := h j t
    omega
  intro i hi
  refine le_antisymm (rising_bound h₀ h₁ h i hi) ?_
  induction i with
  | zero => omega
  | succ i ih =>
    have := step (i+1) hi (by omega)
    exact lt_of_le_of_lt (ih (by omega)) this
end

section
/-! I, §7.1. Use bounded orders at the generic points so no prior finiteness or thickness assumption is needed. -/
variable [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))]
    {y : Y} {c : X ⟶ Y} {t : Y.presheaf.stalk y} {n : ℕ}

/-- The internal components have indices 1 through n. The two occurrences of
the root are at 0 and n+1. The same two-pointed line may be used for every
component by choosing its parametrization. -/
structure Walk (K : Type u) [Field K] (E : Scheme.{u})
    [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))]
    (c : X ⟶ Y) (t : Y.presheaf.stalk y) (n : ℕ) where
  pos : 0 < n
  line : ℕ → (E ⟶ X)
  closed : ∀ i, IsClosedImmersion (line i)
  L : ℕ → E
  R : ℕ → E
  left : ∀ i ≤ n, Order.coheight (L (i+1)) = 1
  right : ∀ i ≤ n, Order.coheight (R i) = 1
  joint : ∀ i, i ≤ n → Joint (line i) (line (i+1)) (R i) (L (i+1)) c t
  inside : ∀ i, 0 < i → i ≤ n → Component K (line i) (L i) (R i) c t

namespace Walk

variable (d : Walk K E c t n) (g : Y.presheaf.stalk y)

open Classical
def height (i : ℕ) : ℕ :=
  if h : 0 < i ∧ i ≤ n then Nat.findGreatest ((d.inside i h.1 h.2).Divides g) (n+1) else 0

theorem start : d.height g 0 = 0 := by simp [height]

theorem cap (i : ℕ) : d.height g i ≤ n+1 := by
  unfold height
  split
  · exact Nat.findGreatest_le _
  exact Nat.zero_le _

theorem lower (i : ℕ) (hi : 0 < i) (v : i ≤ n) :
    (d.inside i hi v).Divides g (d.height g i) := by
  rw [height,dite_eq_left ⟨hi,v⟩]
  apply Nat.findGreatest_spec (Nat.zero_le _)
  simp [Internal.Divides]

theorem next (i : ℕ) (hi : 0 < i) (v : i ≤ n) (w : d.height g i ≤ n) :
    ¬ (d.inside i hi v).Divides g (d.height g i+1) := by
  rw [height,dite_eq_left ⟨hi,v⟩] at w ⊢
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (Nat.succ_le_succ w)

end Walk
end

section
/-! I, §7.1. Orders from the previous and following components give the local divisibilities. -/
variable [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))]
    {y : Y} {c : X ⟶ Y} {t : Y.presheaf.stalk y} {n : ℕ}
variable [AlgebraicGeometry.IsIntegral X]

namespace Walk
variable (d : Walk K E c t n) (g : Y.presheaf.stalk y)

theorem from_left (i : ℕ) (hi : i < n) :
    (d.joint i hi.le).reverse.a ^ d.height g i ∣ (d.joint i hi.le).reverse.read g := by
  by_cases e : 0 < i
  · exact (d.joint _ _).reverse.other_side (d.inside i e hi.le).toInternal (d.lower g i e hi.le)
  have f : i = 0 := by omega
  have : d.height g i = 0 := by rw [f,d.start]
  rw [this,pow_zero]
  exact one_dvd _

theorem from_right (i : ℕ) (hi : i < n) :
    (d.joint i hi.le).a ^ d.height g (i+1) ∣ (d.joint i hi.le).read g :=
  (d.joint i hi.le).other_side (d.inside (i+1) (by omega) hi).toInternal
    (d.lower g (i+1) (by omega) hi)

theorem initial (h : (d.joint 0 (Nat.zero_le n)).read g ∉ maximalIdeal _ ^ 2) :
    d.height g 1 ≤ 1 := by
  by_contra! h₁
  have a := d.inside 1 one_pos d.pos
  have k := (d.joint 0 (Nat.zero_le n)).reverse.first_order a.toInternal (g:=g) h
  exact k ((pow_dvd_pow _ h₁).trans (d.lower g 1 one_pos d.pos))

end Walk
end

end
end EPI.FastChain.Thickness
