import EPIIIndependentLaurentMonomialSubstitution
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Sigma.Basic

/-! Strict ordering at each actual label makes the prescribed prefix the
unique coordinatewise minimum for the independent Laurent exponent.
No minimum or coefficient is assumed. -/
namespace EPI.Polar.IndependentLaurent
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
variable {I J : Type*}

/-- Exchange the omitted and added slots across a strict cut. -/
theorem strict_cut_cost [DecidableEq J] (S T : Finset J) (c : J → ℕ)
    (hCard : S.card = T.card)
    (hSep : ∀ x ∈ S, ∀ y ∈ T, y ∉ S → c x < c y) (hNe : S ≠ T) :
    ∑ x ∈ S, c x < ∑ x ∈ T, c x := by
  classical
  let E := S \ T
  let F := T \ S
  have hEF : E.card = F.card := card_sdiff_eq_card_sdiff_iff.mpr hCard
  have hE : E.Nonempty := by
    by_contra hn
    have hSub : S ⊆ T :=
      sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)
    exact hNe (eq_of_subset_of_card_le hSub hCard.ge)
  let e : E ≃ F := Finset.equivOfCardEq hEF
  have hPair (x : E) : c x.val < c (e x).val :=
    hSep _ (mem_sdiff.mp x.property).1 _ (mem_sdiff.mp (e x).property).1
      (mem_sdiff.mp (e x).property).2
  have hLT : (∑ x : E, c x.val) < ∑ x : E, c (e x).val := by
    apply sum_lt_sum
    · intro x _
      exact (hPair x).le
    · obtain ⟨x, hx⟩ := hE
      exact ⟨⟨x, hx⟩, mem_univ _, hPair ⟨x, hx⟩⟩
  have hLTF : (∑ x : E, c x.val) < ∑ y : F, c y.val :=
    hLT.trans_eq (e.sum_comp (fun y : F => c y.val))
  have hDiff : (∑ x ∈ S \ T, c x) < ∑ y ∈ T \ S, c y := by
    simpa only [sum_coe_sort] using hLTF
  have hS := sum_inter_add_sum_sdiff S T c
  have hT := sum_inter_add_sum_sdiff T S c
  rw [inter_comm T S] at hT
  omega

/-- For a squarefree exponent, the weighted exponent at a label is the
sum of precisely its slots at that label. -/
theorem squarefree_label_cost (label : J → I) (c : J → ℕ)
    (d : J →₀ ℕ) (h : ∀ j, d j ≤ 1) (i : I) :
    pushExponent (fun j => Finsupp.single (label j) (c j)) d i =
      ∑ j ∈ d.support.filter (fun j => label j = i), c j := by
  classical
  rw [pushExponent, Finsupp.sum_apply, Finsupp.sum, sum_filter]
  apply sum_congr rfl
  intro j hj
  have hOne : d j = 1 := by
    have hNZ := Finsupp.mem_support_iff.mp hj
    have hLe := h j
    omega
  rw [hOne, one_nsmul]
  simp [Finsupp.single_apply]

/-- Fixed rate counts and componentwise no larger cost force a given
strict-cut squarefree roster to be the only support. -/
theorem labelled_strict_cut_unique
    (label : J → I) (c : J → ℕ) (s d : J →₀ ℕ)
    (hS : ∀ j, s j ≤ 1) (hd : ∀ j, d j ≤ 1)
    (hCount : pushExponent (fun j => Finsupp.single (label j) 1) d =
      pushExponent (fun j => Finsupp.single (label j) 1) s)
    (hCost : pushExponent (fun j => Finsupp.single (label j) (c j)) d ≤
      pushExponent (fun j => Finsupp.single (label j) (c j)) s)
    (hSep : ∀ x ∈ s.support, ∀ y ∉ s.support, label x = label y → c x < c y) :
    d = s := by
  classical
  have hEq (i : I) : s.support.filter (fun j => label j = i) =
      d.support.filter (fun j => label j = i) := by
    let S := s.support.filter (fun j => label j = i)
    let T := d.support.filter (fun j => label j = i)
    have hCounti := congrArg (fun f : I →₀ ℕ => f i) hCount
    change pushExponent (fun j => Finsupp.single (label j) 1) d i =
      pushExponent (fun j => Finsupp.single (label j) 1) s i at hCounti
    rw [squarefree_label_cost label (fun _ => 1) d hd i,
      squarefree_label_cost label (fun _ => 1) s hS i] at hCounti
    have hCard : S.card = T.card := by
      simpa [S, T] using hCounti.symm
    have hCosti := Finsupp.le_def.mp hCost i
    rw [squarefree_label_cost label c d hd i,
      squarefree_label_cost label c s hS i] at hCosti
    change (∑ y ∈ T, c y) ≤ ∑ x ∈ S, c x at hCosti
    by_contra hNe
    have hSepi : ∀ x ∈ S, ∀ y ∈ T, y ∉ S → c x < c y := by
      intro x hx y hy hyS
      obtain ⟨hxS, hxi⟩ := mem_filter.mp hx
      obtain ⟨_, hyi⟩ := mem_filter.mp hy
      have hyNot : y ∉ s.support := fun hy' => hyS (mem_filter.mpr ⟨hy', hyi⟩)
      exact hSep x hxS y hyNot (hxi.trans hyi.symm)
    exact (not_lt_of_ge hCosti) (strict_cut_cost S T c hCard hSepi hNe)
  have hSupport : s.support = d.support := by
    ext j
    constructor
    · intro hj
      have h : j ∈ s.support.filter (fun x => label x = label j) :=
        mem_filter.mpr ⟨hj, rfl⟩
      rw [hEq (label j)] at h
      exact (mem_filter.mp h).1
    · intro hj
      have h : j ∈ d.support.filter (fun x => label x = label j) :=
        mem_filter.mpr ⟨hj, rfl⟩
      rw [← hEq (label j)] at h
      exact (mem_filter.mp h).1
  ext j
  by_cases hj : j ∈ s.support
  · have hdj : j ∈ d.support := hSupport ▸ hj
    have h₁ := Finsupp.mem_support_iff.mp hj
    have h₂ := Finsupp.mem_support_iff.mp hdj
    have h₃ := hS j
    have h₄ := hd j
    omega
  · have hdj : j ∉ d.support := hSupport ▸ hj
    exact (Finsupp.notMem_support_iff.mp hdj).trans
      (Finsupp.notMem_support_iff.mp hj).symm

/-- Actual inclusion of the prescribed first a_i slots of each label. -/
def prefixRoster (a b : I → ℕ) (h : a ≤ b) :
    (Σ i, Fin (a i)) → (Σ i, Fin (b i)) :=
  Sigma.map id (fun i => Fin.castLE (h i))

theorem prefixRoster_injective (a b : I → ℕ) (h : a ≤ b) :
    Function.Injective (prefixRoster a b h) :=
  Function.Injective.sigma_map Function.injective_id (fun i => Fin.castLE_injective (h i))

variable [Fintype I] [DecidableEq I]

def prefixExponent (a b : I → ℕ) (h : a ≤ b) : (Σ i, Fin (b i)) →₀ ℕ :=
  (Finsupp.indicator univ (fun _ _ => 1)).mapDomain (prefixRoster a b h)

theorem prefixExponent_apply (a b : I → ℕ) (h : a ≤ b) (x : Σ i, Fin (b i)) :
    prefixExponent a b h x = if x.2.val < a x.1 then 1 else 0 := by
  classical
  rcases x with ⟨i, j⟩
  by_cases hj : j.val < a i
  · let x : Σ i, Fin (a i) := ⟨i, ⟨j.val, hj⟩⟩
    have he : prefixRoster a b h x = ⟨i, j⟩ :=
      Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    rw [ite_eq_left hj, ← he, prefixExponent,
      Finsupp.mapDomain_apply_of_injective (prefixRoster_injective a b h)]
    simp [Finsupp.indicator_apply]
  · have hNot : (⟨i, j⟩ : Σ i, Fin (b i)) ∉ Set.range (prefixRoster a b h) := by
      rintro ⟨⟨k, z⟩, hz⟩
      have hki : k = i := congrArg Sigma.fst hz
      subst k
      have he : z.val = j.val := congrArg (fun w : Σ i, Fin (b i) => w.2.val) hz
      exact hj (by rw [← he]; exact z.isLt)
    rw [ite_eq_right hj, prefixExponent, Finsupp.mapDomain_of_notMem_range _ _ hNot]

/-- The exact initial roster is the unique candidate with its own
per-label counts and no greater shifted Laurent costs. The cross-cut
strict inequalities follow from strict descending poles, even when all
regular remainder slots share the same last weight. -/
theorem ordered_prefix_unique (a b : I → ℕ) (h : a ≤ b)
    (c : (Σ i, Fin (b i)) → ℕ) (d : (Σ i, Fin (b i)) →₀ ℕ)
    (hd : ∀ j, d j ≤ 1)
    (hCount : pushExponent (fun j => Finsupp.single j.1 1) d =
      pushExponent (fun j => Finsupp.single j.1 1) (prefixExponent a b h))
    (hCost : pushExponent (fun j => Finsupp.single j.1 (c j)) d ≤
      pushExponent (fun j => Finsupp.single j.1 (c j)) (prefixExponent a b h))
    (hStrict : ∀ i (x y : Fin (b i)), x.val < a i → a i ≤ y.val →
      c ⟨i, x⟩ < c ⟨i, y⟩) :
    d = prefixExponent a b h := by
  classical
  have hS : ∀ j, prefixExponent a b h j ≤ 1 := by
    intro j
    rw [prefixExponent_apply]
    split_ifs <;> omega
  apply labelled_strict_cut_unique Sigma.fst c (prefixExponent a b h) d hS hd hCount hCost
  intro x hx y hy hxy
  have hx' := Finsupp.mem_support_iff.mp hx
  have hy' := Finsupp.notMem_support_iff.mp hy
  rw [prefixExponent_apply] at hx' hy'
  have hxLt : x.2.val < a x.1 := by
    by_contra hh
    exact hx' (ite_eq_right hh)
  have hyGe : a y.1 ≤ y.2.val := by
    by_contra! hh
    rw [ite_eq_left hh] at hy'
    omega
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  change i = j at hxy
  subst j
  exact hStrict i x y hxLt hyGe

end
end EPI.Polar.IndependentLaurent
