import EPIPaperICommonChainTameNode
import EPIPaperICommonChainPrescribedRanks

/-! I, §§7.1, 8.1. A single pair of models removes both nodal conditions. The four strict pole inequalities are equivalent to unit corrections on both chains. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.TwistedNode
variable {n : ℕ} {a b : ℤ} {d : ℕ → ℤ} {K : Type*} [Field K]

section
/-! The very same ramification and paired long and short models that realize the ranks give unique descent of all coarse columns at both twisted nodes. -/
open EPI.Incidence.Coble EPI.Mixed EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
variable {p : Problem} {m₀ : Ten → ℤ} {μ : ℤ} {l s : ℚ}
  {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ}

universe u

theorem Realized.both_nodes (h : Realized p m₀ μ P R l s) :
    ∃ k : ℕ, 0 < k ∧ ∃ (A : LongModel k m₀ p.ν l) (B : ShortModel k m₀ μ s),
      (∀ i, i < p.a →
        UnitTwist (inner 15 k) (A.degree p.n i) (P 0 i) (P 1 (p.n-i)) ∧
        UnitTwist (inner 5 k) (B.degree p.n i) (P 2 i) (R (p.n-i))) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K],
      FreeNode K (inner 15 k) (fun i : Fin p.a => A.degree p.n i)
        (fun i => P 0 i) (fun i => P 1 (p.n-i)) ∧
      FreeNode K (inner 5 k) (fun i : Fin p.a => B.degree p.n i)
        (fun i => P 2 i) (fun i => R (p.n-i)) := by
  obtain ⟨k,hk,A,B,u⟩ := h
  refine ⟨k,hk,A,B,u,?_⟩
  intro K _ _ _
  exact ⟨freeNode_of_unit K (fun i => (u i i.isLt).1),
    freeNode_of_unit K (fun i => (u i i.isLt).2)⟩
end

section
/-! The unit correction on an actual chain is equivalent to both strict endpoint inequalities. -/
open EPI.Moment

theorem Ends.unit_iff {x y : ℚ} (h : Ends n d x y) :
    UnitTwist n d a b ↔ Strict (x:ℝ) a ∧ Strict (y:ℝ) b := by
  constructor
  · intro p
    obtain ⟨u,v,w,t⟩ := p.strict h
    exact ⟨⟨by exact_mod_cast u,by exact_mod_cast v⟩,
      ⟨by exact_mod_cast w,by exact_mod_cast t⟩⟩
  · exact fun p => h.unit p.1 p.2

theorem Ends.character_exponents {x y : ℚ} (h : Ends n d x y) (w : UnitTwist n d a b) :
    (leftResidue n d a : ℚ) = ((n:ℚ)+1) * Int.fract x ∧
      (rightResidue n d b : ℚ) = ((n:ℚ)+1) * Int.fract y := by
  obtain ⟨u,v,z,t⟩ := w.strict h
  have hx : ⌊x⌋ = a := Int.floor_eq_iff.mpr ⟨u.le,v⟩
  have hy : ⌊y⌋ = b := Int.floor_eq_iff.mpr ⟨z.le,t⟩
  rw [Int.fract,Int.fract,hx,hy]
  exact w.exponents h
end

section
/-! Conversely, any actual unit correction forces all four strict pole arrays, with the reversed column on each second branch. -/
open EPI.Incidence.Coble EPI.Mixed EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
variable {p : Problem} {m₀ : Ten → ℤ} {μ : ℤ} {l s : ℚ}
  {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ}

theorem Realized.fits (h : Realized p m₀ μ P R l s)
    (hl : 0 < l) (hl' : l < 1) (hs : 0 < s) (hs' : s < 1) :
    Fits p m₀ μ P R l s := by
  obtain ⟨_,_,A,B,w⟩ := h
  refine ⟨by exact_mod_cast hl,by exact_mod_cast hl',by exact_mod_cast hs,
    by exact_mod_cast hs',?_⟩
  intro i hi
  have a : i ≤ p.n := by unfold Problem.n; omega
  have r : p.n-i < p.a := by unfold Problem.n; omega
  have f := (A.columns p.n i a).unit_iff.mp (w i hi).1
  have g := (B.columns p.n i a).unit_iff.mp (w i hi).2
  have u := (A.columns p.n (p.n-i) (Nat.sub_le ..)).unit_iff.mp (w (p.n-i) r).1
  have v := (B.columns p.n (p.n-i) (Nat.sub_le ..)).unit_iff.mp (w (p.n-i) r).2
  rw [Nat.sub_sub_self a] at u v
  refine ⟨?_,?_,?_,?_⟩
  · unfold Problem.κ Problem.c
    convert f.1 using 1
    unfold pole
    push_cast
    ring
  · unfold Problem.κ Problem.c
    convert u.2 using 1
    unfold pole
    push_cast
    ring
  · unfold pole3 phase Problem.c
    convert g.1 using 1
    unfold pole
    push_cast
    ring
  · unfold pole4 phase Problem.c
    convert v.2 using 1
    unfold pole
    push_cast
    ring

theorem fits_iff_chain (hm : 8 ∣ Slots.long m₀ - 4*p.ν)
    (hl : 0 < l) (hl' : l < 1) (hs : 0 < s) (hs' : s < 1) :
    Fits p m₀ μ P R l s ↔ Realized p m₀ μ P R l s :=
  ⟨fun h => h.realized hm,fun h => h.fits hl hl' hs hs'⟩
end

end
end EPI.FastChain
