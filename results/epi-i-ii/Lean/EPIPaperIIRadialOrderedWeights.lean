import EPIPaperIIRadialBalancedCuts

/-! A balanced order and successive cuts for all normalized lists of ratio 1.00005. -/

namespace BiranII.RadialCuts
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Tail (root_bounds)
variable {r d t b e g x y z : ℝ}

section
/-! A balanced ordering exists for any centered real list. -/
variable {ι : Type*} [Fintype ι]

theorem extend_partial {u : ι → ℝ} {a b : ℝ} (hz : ∑ i, u i = 0)
    (hw : ∀ i, a ≤ u i ∧ u i ≤ b)
    (s : Finset ι) (hs : s.card < Fintype.card ι)
    (he : a ≤ ∑ i ∈ s, u i) (hf : ∑ i ∈ s, u i ≤ b) :
    ∃ t : Finset ι, s ⊆ t ∧ t.card = s.card+1 ∧
        a ≤ ∑ i ∈ t, u i ∧ ∑ i ∈ t, u i ≤ b := by
  classical
  have hn : (univ \ s).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  have ht := sum_sdiff (f := u) (subset_univ s)
  rw [hz] at ht
  by_cases ha : 0 ≤ ∑ i ∈ s, u i
  · have hl : ∑ i ∈ univ \ s, u i ≤ ∑ _ ∈ univ \ s, (0:ℝ) := by
      rw [sum_const_zero]
      linarith
    obtain ⟨i,hi,hu⟩ := exists_le_of_sum_le hn hl
    have hn' := (mem_sdiff.mp hi).2
    refine ⟨insert i s,subset_insert _ _,card_insert_of_notMem hn',?_⟩
    rw [sum_insert hn']
    exact ⟨by linarith [(hw i).1],by linarith⟩
  have hl : ∑ _ ∈ univ \ s, (0:ℝ) ≤ ∑ i ∈ univ \ s, u i := by
    rw [sum_const_zero]
    linarith
  obtain ⟨i,hi,hu⟩ := exists_le_of_sum_le hn hl
  have hn' := (mem_sdiff.mp hi).2
  refine ⟨insert i s,subset_insert _ _,card_insert_of_notMem hn',?_⟩
  rw [sum_insert hn']
  exact ⟨by linarith,by linarith [(hw i).2]⟩

def chain (S : ℕ → Finset ι) (k : ℕ) :=
  S 0 = ∅ ∧ (∀ j ≤ k, (S j).card = j) ∧ ∀ j < k, S j ⊆ S (j+1)

theorem arrange {u : ι → ℝ} {a b : ℝ} (hz : ∑ i, u i = 0) (ha : a ≤ 0) (hb : 0 ≤ b)
    (hw : ∀ i, a ≤ u i ∧ u i ≤ b) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    ∃ S : ℕ → Finset ι, chain S k ∧
      ∀ j ≤ k, a ≤ ∑ i ∈ S j, u i ∧ ∑ i ∈ S j, u i ≤ b := by
  induction k with
  | zero =>
    refine ⟨fun _ => ∅,⟨rfl,?_,fun j hj => False.elim (by omega)⟩,?_⟩
    · intro j hj
      rw [card_empty]
      omega
    intro j _
    rw [sum_empty]
    exact ⟨ha,hb⟩
  | succ k ih =>
    obtain ⟨S,⟨he,hc,hm⟩,hs⟩ := ih (by omega)
    have hk' := hc k le_rfl
    obtain ⟨t,ht,hn,hl,hu⟩ := extend_partial hz hw (S k)
      (by omega) (hs k le_rfl).1 (hs k le_rfl).2
    let T (j : ℕ) := if j ≤ k then S j else t
    have ht' : T (k+1) = t := by simp [T]
    have heq (j : ℕ) (hj : j ≤ k) : T j = S j := by simp [T,hj]
    refine ⟨T,⟨(heq _ (Nat.zero_le _)).trans he,?_,?_⟩,?_⟩
    · intro j hj
      by_cases h : j = k+1
      · rw [h,ht',hn,hk']
      rw [heq _ (by omega),hc _ (by omega)]
    · intro j hj
      by_cases h : j = k
      · rw [h,ht',heq _ le_rfl]
        exact ht
      rw [heq _ (by omega),heq _ (by omega)]
      exact hm _ (by omega)
    intro j hj
    by_cases h : j = k+1
    · rw [h,ht']
      exact ⟨hl,hu⟩
    rw [heq _ (by omega)]
    exact hs _ (by omega)
end

section
/-! Order the squared weights so every consecutive interval has absolute discrepancy ≤ 0.00011. -/
variable {ι : Type*} [Fintype ι]

theorem weight_range {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (h : ∀ i j, w i ≤ 1.00005*w j) (hm : ∑ i, w i^2 = (Fintype.card ι : ℝ)) :
    (∀ i, |w i-1| ≤ 0.00005) ∧
      ∃ a b : ℝ, a ≤ 0 ∧ 0 ≤ b ∧ b-a ≤ 0.00011 ∧
        ∀ i, a ≤ w i^2-1 ∧ w i^2-1 ≤ b := by
  have ha : ∑ i, (w i^2-1) = (0:ℝ) := by
    simp only [sum_sub_distrib,hm,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_self]
  cases isEmpty_or_nonempty ι with
  | inl he =>
    exact ⟨fun i => isEmptyElim i,0,0,le_rfl,le_rfl,by norm_num,fun i => isEmptyElim i⟩
  | inr he =>
    obtain ⟨u,_,hu⟩ := exists_min_image univ w univ_nonempty
    obtain ⟨v,_,hv⟩ := exists_max_image univ w univ_nonempty
    have hu' : w u ≤ 1 := by
      by_contra! hh
      have : 0 < ∑ i, (w i^2-1) :=
        sum_pos (fun i hi => by nlinarith [hu i hi]) univ_nonempty
      linarith
    have hv' : 1 ≤ w v := by
      by_contra! hh
      have : ∑ i, (w i^2-1) < 0 :=
        sum_neg (fun i hi => by nlinarith [hv i hi,hw i]) univ_nonempty
      linarith
    refine ⟨fun i => abs_le.mpr ⟨by linarith [h v i],by linarith [h i u]⟩,
      w u^2-1,w v^2-1,by nlinarith [hw u],by nlinarith,?_,?_⟩
    · nlinarith [hw v,h v u,hw u,
        mul_nonneg (sub_nonneg.mpr (h v u)) (show 0 ≤ 1.00005*w u+w v by
          linarith [hw u,hw v])]
    intro i
    constructor
    · nlinarith [hw u,hu i (mem_univ i)]
    nlinarith [hw i,hv i (mem_univ i)]

def mass (w : ι → ℝ) (S : ℕ → Finset ι) (j : ℕ) := ∑ i ∈ S j, w i^2

theorem in_order {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (h : ∀ i j, w i ≤ 1.00005*w j) (hm : ∑ i, w i^2 = (Fintype.card ι : ℝ)) :
    ∃ S : ℕ → Finset ι, chain S (Fintype.card ι) ∧
      balanced (mass w S) (Fintype.card ι) := by
  obtain ⟨a,b,ha,hb,he,hs⟩ := (weight_range hw h hm).2
  have hz : ∑ i, (w i^2-1) = (0:ℝ) := by
    simp only [sum_sub_distrib,hm,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_self]
  obtain ⟨S,ht,hp⟩ := arrange hz ha hb hs _ le_rfl
  have hall (k : ℕ) (hk : k ≤ Fintype.card ι) :
      a ≤ mass w S k - k ∧ mass w S k - k ≤ b := by
    have hd := hp k hk
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,ht.2.1 _ hk] at hd
    exact hd
  refine ⟨S,ht,?_⟩
  intro i k hi hk
  obtain ⟨hc,hd⟩ := hall k hk
  obtain ⟨hf,hg⟩ := hall i (hi.trans hk)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end

section
/-! Use consecutive blocks of nine at every step, with both total and local mass estimates. -/
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem chain_mono {S : ℕ → Finset ι} {n i j : ℕ} (hs : chain S n)
    (hi : i ≤ j) (hj : j ≤ n) : S i ⊆ S j := by
  induction hi with
  | refl => exact Subset.rfl
  | step h ih =>
    exact Subset.trans (ih (by omega)) (hs.2.2 _ (by omega))

omit [Fintype ι] in
theorem local_mass [DecidableEq ι] {w : ι → ℝ} {S : ℕ → Finset ι} {n i : ℕ}
    (hs : chain S n) (hb : balanced (mass w S) n) (hi : i+9 ≤ n) :
    (S (i+9) \ S i).card = 9 ∧ |(∑ t ∈ S (i+9) \ S i, w t^2)-9| ≤ 0.00011 := by
  have hl : i ≤ i+9 := by omega
  have hm := chain_mono hs hl hi
  constructor
  · rw [card_sdiff_of_subset hm,hs.2.1 _ hi,hs.2.1 _ (hl.trans hi)]
    omega
  have he := hb i _ hl hi
  have hd : (∑ t ∈ S (i+9) \ S i, w t^2) = mass w S (i+9) - mass w S i :=
    eq_sub_of_add_eq (sum_sdiff (f := fun t => w t^2) hm)
  rw [hd]
  rw [Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_left] at he
  exact he

theorem ordinary {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (h : ∀ i j, w i ≤ 1.00005*w j) (hm : ∑ i, w i^2 = (Fintype.card ι : ℝ))
    (hc : 570000000 ≤ Fintype.card ι) (hn : Fintype.card ι%9 = 1) :
    ∃ (S : ℕ → Finset ι) (l : ℕ) (f : ℕ → ℕ),
      chain S (Fintype.card ι) ∧ balanced (mass w S) (Fintype.card ι) ∧
      6416 ≤ l ∧ f 0 = 100000000 ∧ f l = Fintype.card ι ∧
      ∀ j < l, (∃ k : ℕ, f (j+1) = f j + 9*(2*k+1)) ∧
        |√(mass w S (f (j+1)))-√(mass w S (f j))-(EPI.Tail.r-1)| ≤ 0.00091 := by
  obtain ⟨S,hs,hb⟩ := in_order hw h hm
  have hz : mass w S 0 = 0 := by rw [mass,hs.1,sum_empty]
  have he : mass w S (Fintype.card ι) = (Fintype.card ι : ℝ) := by
    rw [mass,(card_eq_iff_eq_univ _).mp (hs.2.1 _ le_rfl)]
    exact hm
  obtain ⟨l,f,hl,hf,hn',hr⟩ := cumulative hb
    (fun k _ => sum_nonneg (fun t _ => sq_nonneg _)) hz he hc hn
  exact ⟨S,l,f,hs,hb,hl,hf,hn',hr⟩
end

end
end BiranII.RadialCuts
