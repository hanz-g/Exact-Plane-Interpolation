import EPIPaperICommonCoarseReadOrderedColumns
import EPIPaperICommonChainCharacterSlots
import EPIPaperICommonFastModelOrdinaryAndAxisOrders

/-! I, §7.5. From the two sharp chain tests to paired columns, the shift at infinity and the opposite nontrivial characters. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. Match complementary labels once. The right action is inverse and the right rows are exchanged. -/
open Descent EPI.Incidence.Coble.TwistedNode
variable {k m : ℕ} {K : Type u} [Field K] {ξ : K}
    {x₀ x₁ z : ℤ × ℤ} {a b : ℕ → ℤ}

/-- Target orders in the two rational generators, written before
the exchange on the opposite branch. -/
structure PairedTarget (k m : ℕ) (x₀ x₁ z : ℤ × ℤ) (a b : ℕ → ℤ) : Prop where
  columns : ∀ j : Fin (k+1), columnOrders x₀ x₁ z k j = (a j.val,b (k-j.val))
  balanced : ∀ j : Fin (k+1), (m:ℤ) ∣ a j.val + b (k-j.val)
  free : ∀ j : Fin (k+1), residue m (a j.val) ≠ 0

theorem PairedTarget.left (t : PairedTarget k m x₀ x₁ z a b) (j : Fin (k+1)) :
    a j.val = columnWeight x₀.1 x₁.1 z.1 k j :=
  (congrArg Prod.fst (t.columns j)).symm

theorem PairedTarget.right (t : PairedTarget k m x₀ x₁ z a b) (j : Fin (k+1)) :
    b j.val = columnWeight x₁.2 x₀.2 z.2 k j := by
  have e : columnWeight x₀.2 x₁.2 z.2 k j.rev = b (k-j.rev.val) :=
    congrArg Prod.snd (t.columns j.rev)
  rw [show j.rev.val = k-j.val by rw [Fin.val_rev];omega,Nat.sub_sub_self (by omega)] at e
  rw [← e,columnWeight,columnWeight,show j.rev.val = k-j.val by rw [Fin.val_rev];omega,
    Nat.sub_sub_self (by omega)]
  abel

theorem PairedTarget.opposite (t : PairedTarget k m x₀ x₁ z a b) (h : IsPrimitiveRoot ξ m)
    (hm : m ≠ 0) (j : Fin (k+1)) :
    cyclicScalars ξ 1 ^ b j.val = ξ ^ residue m (a (Fin.revPerm j).val) := by
  obtain ⟨c,q⟩ := t.balanced j.rev
  rw [show j.rev.val = k-j.val by rw [Fin.val_rev];omega,Nat.sub_sub_self (by omega)] at q
  have z := h.ne_zero hm
  rw [residue_value h hm]
  change (ξ⁻¹) ^ b j.val = ξ ^ a j.rev.val
  rw [inv_zpow,show j.rev.val = k-j.val by rw [Fin.val_rev];omega]
  apply inv_eq_of_mul_eq_one_right
  rw [← zpow_add₀ z,add_comm (b j.val)]
  rw [q,zpow_mul,zpow_natCast,h.pow_eq_one,one_zpow]
end

section
/-! I, §7.5. The two chain tests force nontrivial labels and opposite characters including the ordinary degree at infinity. -/
open Descent EPI.Incidence.Coble.TwistedNode
variable {k m : ℕ} {K : Type u} [Field K] {ξ : K}
    {x₀ x₁ z : ℤ × ℤ} {a b : ℕ → ℤ}
variable {n : ℕ} {a₀ b₀ : ℤ} {p : ℕ → ℤ}

theorem nontrivial_column (v : UnitTwist n p a₀ b₀) (e : n+1 = m) :
    residue m (left n p) ≠ 0 := by
  subst m
  obtain ⟨j,h,u,_⟩ := v.position
  rw [residue,Nat.cast_succ,sub_eq_iff_eq_add.mp u,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem target_from_chain (h : n+1 = m)
    (r : ℕ → ℕ → ℤ) (E : ℤ)
    (w : ∀ j : Fin (k+1), ∃ a b, UnitTwist n (r j.val) a b)
    (g : ∀ j : Fin (k+1), columnOrders x₀ x₁ z k j =
      (left n (r j.val),(m:ℤ)*E + right n (r j.val)))
    (l : ∀ j : Fin (k+1), a j.val = left n (r j.val))
    (v : ∀ j : Fin (k+1), b (k-j.val) = (m:ℤ)*E + right n (r j.val)) :
    PairedTarget k m x₀ x₁ z a b := by
  constructor
  · intro j; rw [g,l,v]
  · intro j
    rw [l,v,add_left_comm,ends,← Nat.cast_succ,show n.succ = m from h,← mul_add]
    exact dvd_mul_right _ _
  intro j
  rw [l]
  obtain ⟨_,_,t⟩ := w j
  exact nontrivial_column t h
end

section
/-! I, §7.5. The actual long-chain test supplies the balanced nonzero characters and the two exchanged target exponents. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open EPI.Incidence.Coble EPI.Mixed Pole
variable {k n : ℕ} {m₀ : Ten → ℤ} {z μ : ℤ} {l r : ℚ}
    (L : LongModel n (m₀ ∘ Slots.positions) z l)
    (S : ShortModel n (m₀ ∘ Slots.positions) μ r)

theorem column_orders_formula (r : ℕ) (z : ℤ × ℤ) (a b : ℕ → ℤ) (j : Fin (k+1)) :
    columnOrders (chain_orders r a) (chain_orders r b) z k j =
      column_order r z a b k j.val := by
  ext <;> simp only [columnOrders,columnWeight,column_order,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Nat.cast_sub (show j.val ≤ k by omega)] <;> ac_rfl

theorem long_target (hn : 0 < n) (E : ℤ)
    (w : ∀ j : Fin (k+1), ∃ a b, UnitTwist (inner 15 n) (L.degree k j.val) a b) :
    let a := scalar_orders L S E
    let B := paired k (inner 15 n) (inner 5 n) (L.degree k) (S.degree k)
    PairedTarget k (16*n) (chain_orders (inner 15 n) L.first) (chain_orders (inner 15 n) L.second)
      (paired_orders (16*n) (longWeight n) m₀ (a 0) (a 1)) (B.left 0) (B.left 1) := by
  intro a B
  refine target_from_chain ((inner_succ 15 hn).trans (Nat.mul_comm n 16))
    (L.degree k) 0 w ?_ (fun _ => rfl) ?_
  · intro j
    rw [column_orders_formula]
    have g := (column_axes L S hn E k j.val).1
    simpa only [chain_orders,mul_zero,zero_add,a] using g
  intro j
  simp [B,paired,Nat.sub_sub_self (show j.val ≤ k by omega)]
end

section
/-! I, §7.5. The fourth end includes the scalar shift by the full generic degree. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open EPI.Incidence.Coble EPI.Mixed Pole
variable {k n : ℕ} {m₀ : Ten → ℤ} {z μ : ℤ} {l r : ℚ}
    (L : LongModel n (m₀ ∘ Slots.positions) z l)
    (S : ShortModel n (m₀ ∘ Slots.positions) μ r)

theorem short_target (hn : 0 < n) (E : ℤ)
    (w : ∀ j : Fin (k+1), ∃ a b, UnitTwist (inner 5 n) (S.degree k j.val) a b) :
    let a := scalar_orders L S E
    let B := paired k (inner 5 n) (inner 5 n) (S.degree k) (S.degree k)
    PairedTarget k (6*n) (chain_orders (inner 5 n) S.first) (chain_orders (inner 5 n) S.second)
      (paired_orders (6*n) (shortWeight n) m₀ (a 2) (a 3)) (B.left 2) (fun j => (B.index 2 : ℤ) * E + B.last j) := by
  intro a B
  refine target_from_chain ((inner_succ 5 hn).trans (Nat.mul_comm n 6))
    (S.degree k) E w ?_ (fun _ => rfl) ?_
  · intro j
    rw [column_orders_formula]
    have g := (column_axes L S hn E k j.val).2
    exact g.trans (by simp [chain_orders])
  intro j
  simp [B,paired,(inner_succ 5 hn).trans (Nat.mul_comm n 6),Nat.sub_sub_self (show j.val ≤ k by omega)]
end

end
end EPI.FastChain.Coarse
