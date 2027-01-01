import EPI.MatchAllocate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Paper II Lemma 9.1, literal finite linear matroid intersection.
The already checked integral submodular allocation theorem is
specialized to capacity one and finite spans of the actual vectors.
The ambient vector spaces need not be finite-dimensional, and no
infinite-field or characteristic-zero condition is required. -/
namespace EPI.Matching.LinearMatroidIntersection
open Finset Module
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v w r s
variable {P : Type u} (K : Type v) [Field K] {V : Type w}
  [AddCommGroup V] [Module K V]

def rosterSpan (v : P → V) (X : Finset P) : Submodule K V :=
  Submodule.span K (Set.range fun i : X => v i.val)

def rosterRank (v : P → V) (X : Finset P) : ℕ :=
  Module.finrank K (rosterSpan K v X)

private theorem rosterSpan_finite (v : P → V) (X : Finset P) :
    FiniteDimensional K (rosterSpan K v X) :=
  FiniteDimensional.span_of_finite K (Set.finite_range (fun i : X => v i.val))

private theorem rosterSpan_mono (v : P → V) {X Y : Finset P} (h : X ⊆ Y) :
    rosterSpan K v X ≤ rosterSpan K v Y := by
  unfold rosterSpan
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val,h i.property⟩,rfl⟩

theorem rosterRank_mono (v : P → V) : Monotone (rosterRank K v) := by
  intro X Y h
  let _ : FiniteDimensional K (rosterSpan K v Y) := rosterSpan_finite K v Y
  exact Submodule.finrank_mono (rosterSpan_mono K v h)

theorem rosterRank_zero (v : P → V) : rosterRank K v ∅ = 0 := by
  have h : Set.range (fun i : (∅ : Finset P) => v i.val) = ∅ := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact False.elim (Finset.notMem_empty _ i.property)
    · simp
  unfold rosterRank rosterSpan
  rw [h,Submodule.span_empty,finrank_bot]

theorem rosterRank_le_card (v : P → V) (X : Finset P) :
    rosterRank K v X ≤ X.card := by
  have h := finrank_range_le_card (R:=K) (fun i : X => v i.val)
  change Module.finrank K (rosterSpan K v X) ≤ Fintype.card X at h
  simpa [rosterRank] using h

theorem independent_iff_rank (v : P → V) (X : Finset P) :
    LinearIndependent K (fun i : X => v i.val) ↔ X.card ≤ rosterRank K v X := by
  rw [linearIndependent_iff_card_le_finrank_span]
  change Fintype.card X ≤ rosterRank K v X ↔ X.card ≤ rosterRank K v X
  simp

private theorem unit_sum_card (x : P → ℕ) (hx : x ≤ fun _ => 1) (T : Finset P) :
    (∑ i ∈ T, x i) = (T.filter fun i => x i = 1).card := by
  calc
    _ = ∑ i ∈ T, if x i = 1 then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      have h := hx i
      change x i ≤ 1 at h
      split <;> omega
    _ = _ := by simp

variable [DecidableEq P]

private theorem rosterSpan_union (v : P → V) (X Y : Finset P) :
    rosterSpan K v (X ∪ Y) = rosterSpan K v X ⊔ rosterSpan K v Y := by
  have h : Set.range (fun i : ↥(X ∪ Y : Finset P) => v i.val) =
      Set.range (fun i : X => v i.val) ∪ Set.range (fun i : Y => v i.val) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      rcases Finset.mem_union.mp i.property with hi|hi
      · exact Or.inl ⟨⟨i.val,hi⟩,rfl⟩
      · exact Or.inr ⟨⟨i.val,hi⟩,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨⟨i.val,Finset.mem_union.mpr (Or.inl i.property)⟩,rfl⟩
      · exact ⟨⟨i.val,Finset.mem_union.mpr (Or.inr i.property)⟩,rfl⟩
  unfold rosterSpan
  rw [h,Submodule.span_union]

theorem rosterRank_submod (v : P → V) : EPI.Matching.Submod (rosterRank K v) := by
  intro X Y
  let _ : FiniteDimensional K (rosterSpan K v X) := rosterSpan_finite K v X
  let _ : FiniteDimensional K (rosterSpan K v Y) := rosterSpan_finite K v Y
  have h : rosterSpan K v (X ∩ Y) ≤ rosterSpan K v X ⊓ rosterSpan K v Y :=
    le_inf (rosterSpan_mono K v inter_subset_left) (rosterSpan_mono K v inter_subset_right)
  have hle := Submodule.finrank_mono h
  have he := Submodule.finrank_sup_add_finrank_inf_eq (rosterSpan K v X) (rosterSpan K v Y)
  rw [← rosterSpan_union K v X Y] at he
  unfold rosterRank
  omega

theorem rosterRank_union_le (v : P → V) (X Y : Finset P) :
    rosterRank K v (X ∪ Y) ≤ rosterRank K v X + rosterRank K v Y := by
  have h := rosterRank_submod K v X Y
  omega

variable (L : Type r) [Field L] {W : Type s} [AddCommGroup W] [Module L W]
variable [Fintype P]

private theorem common_independent_upper (v : P → V) (w : P → W) (A T : Finset P)
    (hv : LinearIndependent K (fun i : A => v i.val))
    (hw : LinearIndependent L (fun i : A => w i.val)) :
    A.card ≤ rosterRank K v T + rosterRank L w (univ \ T) := by
  let ι₁ : ↥(A ∩ T : Finset P) → A := fun i => ⟨i.val,(Finset.mem_inter.mp i.property).1⟩
  let ι₂ : ↥(A \ T : Finset P) → A := fun i => ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩
  have hι₁ : Function.Injective ι₁ := by
    intro i j h
    have hval : (i : P) = (j : P) := congrArg (fun z : ↥A => (z : P)) h
    exact Subtype.ext hval
  have hι₂ : Function.Injective ι₂ := by
    intro i j h
    have hval : (i : P) = (j : P) := congrArg (fun z : ↥A => (z : P)) h
    exact Subtype.ext hval
  have hv' : LinearIndependent K (fun i : ↥(A ∩ T : Finset P) => v i.val) := hv.comp ι₁ hι₁
  have hw' : LinearIndependent L (fun i : ↥(A \ T : Finset P) => w i.val) := hw.comp ι₂ hι₂
  have h₁ := (independent_iff_rank K v (A ∩ T)).mp hv'
  have h₂ := (independent_iff_rank L w (A \ T)).mp hw'
  have hm₁ : A ∩ T ⊆ T := inter_subset_right
  have hm₂ : A \ T ⊆ (univ : Finset P) \ T := fun i hi =>
    Finset.mem_sdiff.mpr ⟨mem_univ _,(Finset.mem_sdiff.mp hi).2⟩
  have e₁ := h₁.trans (rosterRank_mono K v hm₁)
  have e₂ := h₂.trans (rosterRank_mono L w hm₂)
  have hcard := Finset.card_sdiff_add_card_inter A T
  omega

/-- Exact attainment of the largest common independent cardinality and
the smallest complementary rank sum, with both witnesses. -/
theorem linear_matroid_intersection (v : P → V) (w : P → W) :
    ∃ (A T : Finset P),
      LinearIndependent K (fun i : A => v i.val) ∧
      LinearIndependent L (fun i : A => w i.val) ∧
      A.card = rosterRank K v T + rosterRank L w (univ \ T) ∧
      (∀ B : Finset P, LinearIndependent K (fun i : B => v i.val) →
        LinearIndependent L (fun i : B => w i.val) → B.card ≤ A.card) ∧
      ∀ U : Finset P, A.card ≤ rosterRank K v U + rosterRank L w (univ \ U) := by
  classical
  let cut (T : Finset P) := rosterRank K v T + rosterRank L w (univ \ T)
  obtain ⟨T,_,hT⟩ := Finset.exists_min_image (univ : Finset (Finset P)) cut univ_nonempty
  let a := cut T
  have hCuts : ∀ X Y : Finset P, Disjoint X Y →
      a ≤ EPI.Matching.cost (rosterRank K v) (rosterRank L w) (fun _ : P => 1) X Y := by
    intro X Y hXY
    let Z := (univ : Finset P) \ (X ∪ Y)
    have hCut : (univ : Finset P) \ (X ∪ Z) = Y := by
      ext i
      by_cases hx : i ∈ X
      · have hy : i ∉ Y := Finset.disjoint_left.mp hXY hx
        simp [Z,hx,hy]
      · by_cases hy : i ∈ Y <;> simp [Z,hx,hy]
    have hMin : a ≤ cut (X ∪ Z) := hT _ (mem_univ _)
    change a ≤ rosterRank K v (X ∪ Z) + rosterRank L w (univ \ (X ∪ Z)) at hMin
    rw [hCut] at hMin
    have h₁ := rosterRank_union_le K v X Z
    have h₂ := rosterRank_le_card K v Z
    have hCost : a ≤ rosterRank K v X + rosterRank L w Y + Z.card := by omega
    simpa [EPI.Matching.cost,EPI.Matching.spare,Z] using hCost
  obtain ⟨x,hx,hsum⟩ := (EPI.Matching.counts (c:=fun _ : P => 1) (a:=a)
      (rosterRank_submod K v) (rosterRank_submod L w) (rosterRank_mono L w)
      (rosterRank_zero K v) (rosterRank_zero L w)).mpr hCuts
  let A := (univ : Finset P).filter (fun i => x i = 1)
  have hA : A.card = a := (unit_sum_card x hx.1 univ).symm.trans hsum
  have hA_sum : (∑ i ∈ A, x i) = A.card := by
    calc
      _ = ∑ i ∈ A, (1 : ℕ) := Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
      _ = _ := by simp
  have hA₁ : A.card ≤ rosterRank K v A := by
    rw [← hA_sum]
    exact hx.2.1 A
  have hA₂ : A.card ≤ rosterRank L w A := by
    rw [← hA_sum]
    exact hx.2.2 A
  refine ⟨A,T,(independent_iff_rank K v A).2 hA₁,(independent_iff_rank L w A).2 hA₂,hA,?_,?_⟩
  · intro B hv hw
    rw [hA]
    exact common_independent_upper K L v w B T hv hw
  · intro U
    rw [hA]
    exact hT U (mem_univ U)

end
end EPI.Matching.LinearMatroidIntersection
