import BiranIIPath
import BiranIIAdjacent

/-! Lower Taylor space, weighted scaling, and its complementary scaling.
    The complementary operator is regular at the origin and vanishes there. -/
namespace BiranII
open Module LinearMap
noncomputable section

abbrev Layer (K : Type*) (i : ℕ) := Fin (i+1) → K
abbrev Lower (K : Type*) (k : ℕ) := ∀ i : Fin k, Layer K i.val

variable {K : Type*} [Field K] {k : ℕ}

theorem lower_dimension (K : Type*) [Field K] (k : ℕ) : finrank K (Lower K k) = tri k := by
  unfold Lower Layer
  rw [finrank_pi_fintype]
  simp only [finrank_pi, Fintype.card_fin]
  induction k with
  | zero => simp [tri]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, tri_step]
    simp only [Fin.val_castSucc, Fin.val_last, ih, add_assoc]

def diagonalWeight (w : Fin k → ℕ) (u : K) : Lower K k →ₗ[K] Lower K k :=
  piMap (fun i => u^(w i) • (LinearMap.id : Layer K i.val →ₗ[K] Layer K i.val))

def down (k : ℕ) (u : K) : Lower K k →ₗ[K] Lower K k := diagonalWeight Fin.val u

def up (k : ℕ) (u : K) : Lower K k →ₗ[K] Lower K k :=
  diagonalWeight (fun i => k - i.val) u

theorem up_zero (x : Lower K k) : up k 0 x = 0 := by
  funext i
  change (0 : K)^(k-i.val) • x i = 0
  rw [zero_pow (by omega : k-i.val ≠ 0), zero_smul]

theorem complementary (u : K) (x : Lower K k) : up k u (down k u x) = u^k • x := by
  funext i
  change u^(k-i.val) • (u^i.val • x i) = u^k • x i
  rw [← mul_smul, ← pow_add, Nat.sub_add_cancel i.isLt.le]

theorem complementary_path (x : Lower K k) : polyPath (fun u : K => up k u x) := by
  apply path_pi
  intro i
  exact path_scale (path_const (x i)) (k-i.val)

end
end BiranII
