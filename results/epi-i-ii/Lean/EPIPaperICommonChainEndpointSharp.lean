import EPIPaperICommonChainSlotModel
import EPIPaperICommonChainPrescribedRanks

/-! Horizontal effectiveness is enough for all four bounds, and gives the exact pair of integer minima. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Finset
variable {m n k r : ℕ} {a b t : ℤ} {c d e : ℕ → ℤ}

section
/-! Endpoint orders by summing the horizontal effectiveness inequalities, without twisting the coefficient line. -/
def Effective (n : ℕ) (d c : ℕ → ℤ) : Prop :=
  ∀ i < n, delta c i ≤ d i

theorem Effective.two (h : Effective n d c) :
    (n:ℤ)*c 0 + c (n+1) - ((n:ℤ)+1)*c 1 ≤ left n d ∧
    c 0 + (n:ℤ)*c (n+1) - ((n:ℤ)+1)*c n ≤ right n d := by
  have hl : left n (delta c) ≤ left n d := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h _ (mem_range.mp hi)) ?_
    rw [mem_range] at hi
    omega
  have hr : right n (delta c) ≤ right n d := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h _ (mem_range.mp hi)) ?_
    positivity
  rw [left_delta] at hl
  rw [right_delta] at hr
  constructor
  · linarith only [hl]
  linarith only [hr]

theorem Effective.bound (h : Effective n d c) (u : t ≤ c 0) (v : t ≤ c (n+1)) :
    t - left n d / ((n:ℤ)+1) ≤ c 1 ∧ t - right n d / ((n:ℤ)+1) ≤ c n := by
  obtain ⟨hl,hr⟩ := h.two
  have p : 0 < (n:ℤ)+1 := by positivity
  rw [sub_le_comm,Int.le_ediv_iff_mul_le p,sub_le_comm (b:=right n d / ((n:ℤ)+1)),
    Int.le_ediv_iff_mul_le p]
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_left u (Int.natCast_nonneg n),v]
  linarith only [hr,mul_le_mul_of_nonneg_left v (Int.natCast_nonneg n),u]

theorem Ends.effective {x y : ℚ} (e : Ends n d x y) (h : Effective n d c)
    (u : t ≤ c 0) (v : t ≤ c (n+1)) :
    t - ⌊x⌋ ≤ c 1 ∧ t - ⌊y⌋ ≤ c n := by
  rw [← floor_order e.l,← floor_order e.r]
  exact h.bound u v
end

section
/-! These simultaneous orders are the best possible consequence of the intersection inequalities alone. -/
def SharpPair (n : ℕ) (d : ℕ → ℤ) (a b : ℤ) :=
  (∀ t c, Effective n d c → t ≤ c 0 → t ≤ c (n+1) → t-a ≤ c 1 ∧ t-b ≤ c n) ∧
  ∀ t : ℤ, ∃ c, Effective n d c ∧ c 0=t ∧ c (n+1)=t ∧ c 1=t-a ∧ c n=t-b

theorem sharp_pair (n : ℕ) (d : ℕ → ℤ) :
    SharpPair n d (left n d/((n:ℤ)+1)) (right n d/((n:ℤ)+1)) := by
  refine ⟨fun _ _ h u v => h.bound u v,fun t => ?_⟩
  obtain ⟨c,h₀,he,hl,hr,h⟩ := normalize n d
  refine ⟨fun i => t-c i,?_,by simp only [h₀,sub_zero],by simp only [he,sub_zero],
    by simp only [hl],by simp only [hr]⟩
  intro i hi
  have hu := h i hi
  have hp : 0 ≤ change d c i := by rw [hu];unfold dot;split <;> omega
  unfold change delta at hp
  unfold delta
  linarith only [hp]

theorem Ends.sharp {x y : ℚ} (e : Ends n d x y) :
    SharpPair n d ⌊x⌋ ⌊y⌋ := by
  rw [← floor_order e.l,← floor_order e.r]
  exact sharp_pair n d

theorem UnitTwist.sharp (h : UnitTwist n d a b) : SharpPair n d a b := by
  obtain ⟨c,p,hp,h₀,he,hl,hr,hm⟩ := h
  have u := left_change n d c h₀
  have v := right_change n d c h₀ he
  rw [left_congr hm,left_dot,ite_eq_left hp,he,add_zero] at u
  rw [right_congr hm] at v
  have ta := end_floor (by omega) u.symm (by omega) (by omega)
  have tb := end_floor (by omega) v.symm (right_short ..).1 (right_short ..).2
  rw [← hl,← hr,ta,tb]
  exact sharp_pair n d
end

section
/-! All four arrays are sharp already at the level of the horizontal intersection inequalities. -/
open EPI.Incidence.Coble EPI.Mixed EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
variable {p : Problem} {m₀ : Ten → ℤ} {μ : ℤ} {l s : ℚ}
  {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ}

theorem Realized.sharp (h : Realized p m₀ μ P R l s) :
    ∃ k : ℕ, 0 < k ∧ ∃ (A : LongModel k m₀ p.ν l) (B : ShortModel k m₀ μ s),
      ∀ i, i < p.a →
        SharpPair (inner 15 k) (A.degree p.n i) (P 0 i) (P 1 (p.n-i)) ∧
        SharpPair (inner 5 k) (B.degree p.n i) (P 2 i) (R (p.n-i)) := by
  obtain ⟨k,hk,A,B,f⟩ := h
  exact ⟨k,hk,A,B,fun i hi => ⟨(f i hi).1.sharp,(f i hi).2.sharp⟩⟩
end

end
end EPI.FastChain
