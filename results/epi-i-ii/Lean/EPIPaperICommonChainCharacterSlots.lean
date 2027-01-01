import EPIPaperICommonChainSlotModel
import EPIPaperICommonNodeFrameTargets

/-! I, §7.1. The very position of the unit correction on a resolved chain determines both actual residues. Paired twisted regular charts therefore impose no condition on the coarse columns. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.TwistedNode
variable {n : ℕ} {a b : ℤ} {d : ℕ → ℤ} {K : Type*} [Field K]

section
/-! Read both twisted characters directly from the single unit of residual degree on a resolved chain. -/
def leftResidue (n : ℕ) (d : ℕ → ℤ) (a : ℤ) : ℕ :=
  (left n d - ((n:ℤ)+1)*a).toNat

def rightResidue (n : ℕ) (d : ℕ → ℤ) (b : ℤ) : ℕ :=
  (right n d - ((n:ℤ)+1)*b).toNat

theorem UnitTwist.position (h : UnitTwist n d a b) :
    ∃ p : ℕ, p < n ∧
      left n d - ((n:ℤ)+1)*a = (n:ℤ)-p ∧
      right n d - ((n:ℤ)+1)*b = (p:ℤ)+1 := by
  obtain ⟨c,p,hp,h₀,h₁,ha,hb,u⟩ := h
  have l := left_congr (n:=n) u
  have r := right_congr (n:=n) u
  rw [left_dot,ite_eq_left hp,left_change n d c h₀,h₁,ha,add_zero] at l
  rw [right_dot,ite_eq_left hp,right_change n d c h₀ h₁,hb] at r
  exact ⟨p,hp,l,r⟩

theorem UnitTwist.opposite (h : UnitTwist n d a b) :
    0 < leftResidue n d a ∧ 0 < rightResidue n d b ∧
    leftResidue n d a + rightResidue n d b = n + 1 := by
  obtain ⟨p,hp,l,r⟩ := h.position
  rw [leftResidue,rightResidue,l,r]
  omega
end

section
/-! Verify the literal frame exponents for the chain pole formulas, including negative pole orders. -/
variable {x y : ℚ}

theorem UnitTwist.exponents (h : UnitTwist n d a b) (e : Ends n d x y) :
    (leftResidue n d a : ℚ) = ((n:ℚ)+1)*(x-a) ∧
    (rightResidue n d b : ℚ) = ((n:ℚ)+1)*(y-b) := by
  obtain ⟨p,hp,l,r⟩ := h.position
  have u : (leftResidue n d a : ℤ) = left n d - ((n:ℤ)+1)*a :=
    Int.toNat_of_nonneg (by omega)
  have v : (rightResidue n d b : ℤ) = right n d - ((n:ℤ)+1)*b :=
    Int.toNat_of_nonneg (by omega)
  constructor
  · rw [← Int.cast_natCast,u]
    push_cast
    rw [e.l,mul_sub]
  · rw [← Int.cast_natCast,v]
    push_cast
    rw [e.r,mul_sub]

theorem UnitTwist.strict (h : UnitTwist n d a b) (e : Ends n d x y) :
    (a:ℚ) < x ∧ x < a + 1 ∧ (b:ℚ) < y ∧ y < b + 1 := by
  have ⟨u,v,w⟩ := h.opposite
  have ⟨l,r⟩ := h.exponents e
  have p : 0 < (n:ℚ)+1 := by positivity
  have q : (leftResidue n d a : ℚ) + rightResidue n d b = n + 1 := by exact_mod_cast w
  have i : (0:ℚ) < leftResidue n d a := by positivity
  have j : (0:ℚ) < rightResidue n d b := by positivity
  refine ⟨?_,?_,?_,?_⟩ <;> apply (mul_lt_mul_iff_right₀ p).mp <;>
    linarith only [q,i,j,l,r]
end

section
/-! Use the actual pole arrays to construct the two opposite families of residues in paired regular frames. -/
variable {ι : Type*} {ξ : K} {C : ι → ℕ → ℤ} {A B : ι → ℤ}

def twistedFrame (root : IsPrimitiveRoot ξ (n+1))
    (w : ∀ i, UnitTwist n (C i) (A i) (B i)) (l r : EndFrame K ι) :
    NodeFrame K ι where
  m := n+1
  ξ := ξ
  h := root
  hm := Nat.succ_ne_zero _
  R i := leftResidue n (C i) (A i)
  D i := rightResidue n (C i) (B i)
  hr i := by have h := (w i).opposite; omega
  hd i := by have h := (w i).opposite; omega
  balance i := dvd_of_eq (w i).opposite.2.2.symm
  left := l
  right := r

theorem twistedFrame_no_equations (root : IsPrimitiveRoot ξ (n+1))
    (w : ∀ i, UnitTwist n (C i) (A i) (B i)) (l r : EndFrame K ι)
    (f g : ι → PowerSeries K) :
    ∃! v, (twistedFrame root w l r).OnNode f g v ∧ ∀ i, value K (v i) = 0 :=
  (twistedFrame root w l r).no_equations (fun i => (w i).opposite.1.ne') f g
end

end
end EPI.FastChain
