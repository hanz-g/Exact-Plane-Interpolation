import EPIPaperICommonChainCharacterSlots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

/-! I, §7.1. Primitive characters and free descent of all coarse series at any chain of strict pole orders over a geometric field. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.TwistedNode
variable {n : ℕ} {a b : ℤ} {d : ℕ → ℤ} {K : Type*} [Field K]

section
/-! An algebraically closed field supplies the primitive character at every tame index. -/
open Polynomial

theorem tame_root (j : ℕ) (K : Type*) [Field K] [IsAlgClosed K] [NeZero (j:K)] :
    ∃ ξ : K, IsPrimitiveRoot ξ j := by
  classical
  have : NeZero j := .of_neZero_natCast K
  apply card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp
  rw [Nat.card_congr (rootsOfUnityEquivNthRoots K j),Nat.card_eq_fintype_card]
  change ((nthRoots j (1:K)).attach.dedup).card = j
  have t : (nthRoots j (1:K)).Nodup :=
    nodup_roots (separable_X_pow_sub_C 1 (NeZero.ne (j:K)) one_ne_zero)
  rw [Multiset.dedup_eq_self.mpr (Multiset.nodup_attach.mpr t),Multiset.card_attach,
    nthRoots,← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_X_pow_sub_C]

theorem frame_root (n : ℕ) (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    ∃ ξ : K, IsPrimitiveRoot ξ (n+1) :=
  tame_root _ K
end

section
/-! Uniformly in all unit changes and all reorderings, the prescribed array of twists entails no equations on the coarse power series. -/
variable {ι : Type*}

def FreeNode (K : Type*) [Field K] (n : ℕ) (C : ι → ℕ → ℤ) (A B : ι → ℤ) : Prop :=
  ∃ ξ : K, IsPrimitiveRoot ξ (n+1) ∧
    ∀ (l r : EndFrame K ι) (f g : ι → PowerSeries K),
    ∃! v : ι → SpecialChart K,
      VectorOnNode ξ (Nat.succ_ne_zero n)
        (fun i => leftResidue n (C i) (A i)) (fun i => rightResidue n (C i) (B i))
        (l.read f) (r.read g) v ∧ ∀ i, value K (v i) = 0

theorem freeNode_of_unit (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    {C : ι → ℕ → ℤ} {A B : ι → ℤ} (w : ∀ i, UnitTwist n (C i) (A i) (B i)) :
    FreeNode K n C A B := by
  obtain ⟨ξ,h⟩ := frame_root n K
  exact ⟨ξ,h,twistedFrame_no_equations h w⟩
end

end
end EPI.FastChain
