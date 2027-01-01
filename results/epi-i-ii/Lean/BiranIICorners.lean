import BiranIIRestriction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

/-! The finite maximum of Lemma 2.5. A certificate consists of an upper bound
on every subset, together with attainment at one subset. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def bestCorner (H : Finset ι → ℤ) (cost : ι → ℤ)
    (I J : Finset ι) (u : ℤ) : Prop :=
  (∀ A ⊆ I, H (J ∪ A) - ∑ j ∈ I \ A, cost j ≤ u) ∧
  ∃ A ⊆ I, H (J ∪ A) - ∑ j ∈ I \ A, cost j = u

theorem best_empty (H : Finset ι → ℤ) (cost : ι → ℤ) (J : Finset ι) :
    bestCorner H cost ∅ J (H J) := by
  constructor
  · intro A hA
    have : A = ∅ := Finset.subset_empty.mp hA
    simp [this]
  · exact ⟨∅, Finset.empty_subset _, by simp⟩

theorem corner_skip (H : Finset ι → ℤ) (cost : ι → ℤ) (I J A : Finset ι)
    {i : ι} (hi : i ∉ I) (hA : A ⊆ I) :
    H (J ∪ A) - ∑ j ∈ insert i I \ A, cost j =
      H (J ∪ A) - (∑ j ∈ I \ A, cost j) - cost i := by
  have ha : i ∉ A := fun h => hi (hA h)
  have hb : i ∉ I \ A := fun h => hi (Finset.sdiff_subset h)
  rw [Finset.insert_sdiff_of_notMem I ha, Finset.sum_insert hb]
  omega

theorem corner_take (H : Finset ι → ℤ) (cost : ι → ℤ) (I J A : Finset ι)
    {i : ι} (hi : i ∉ I) :
    H (J ∪ insert i A) - ∑ j ∈ insert i I \ insert i A, cost j =
      H (insert i J ∪ A) - ∑ j ∈ I \ A, cost j := by
  have h : J ∪ insert i A = insert i J ∪ A := by
    ext j
    simp
  have ha : i ∉ I \ A := fun t => hi (Finset.sdiff_subset t)
  rw [h, Finset.insert_sdiff_insert, Finset.sdiff_insert, Finset.erase_eq_of_notMem ha]

theorem corner_upper {H : Finset ι → ℤ} {cost : ι → ℤ} {I J : Finset ι}
    {i : ι} (hi : i ∉ I) {u v : ℤ}
    (l : ∀ A ⊆ I, H (J ∪ A) - ∑ j ∈ I \ A, cost j ≤ u)
    (r : ∀ A ⊆ I, H (insert i J ∪ A) - ∑ j ∈ I \ A, cost j ≤ v) :
    ∀ A ⊆ insert i I, H (J ∪ A) - ∑ j ∈ insert i I \ A, cost j ≤ max (u - cost i) v := by
  intro A hA
  by_cases h : i ∈ A
  · have t := r (A.erase i) (Finset.subset_insert_iff.mp hA)
    rw [← corner_take H cost I J _ hi, Finset.insert_erase h] at t
    exact le_trans t (le_max_right _ _)
  · have ha := (Finset.subset_insert_iff_of_notMem h).mp hA
    rw [corner_skip H cost I J A hi ha]
    have t := l A ha; omega

theorem best_insert {H : Finset ι → ℤ} {cost : ι → ℤ} {I J : Finset ι}
    {i : ι} (hi : i ∉ I) {u v : ℤ}
    (l : bestCorner H cost I J u) (r : bestCorner H cost I (insert i J) v) :
    bestCorner H cost (insert i I) J (max (u - cost i) v) := by
  refine ⟨corner_upper hi l.1 r.1, ?_⟩
  rcases le_total (u - cost i) v with h | h
  · obtain ⟨A, ha, e⟩ := r.2
    refine ⟨insert i A, Finset.insert_subset_insert _ ha, ?_⟩
    rw [corner_take H cost I J A hi, e, max_eq_right h]
  · obtain ⟨A, ha, e⟩ := l.2
    refine ⟨A, ha.trans (Finset.subset_insert _ _), ?_⟩
    rw [corner_skip H cost I J A hi ha, e, max_eq_left h]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {S : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
  [∀ i, FiniteDimensional K (S i)]

def common (L : ι → Submodule K V) (I : Finset ι) : Submodule K V :=
  ⨅ i ∈ I, L i

omit [DecidableEq ι] [FiniteDimensional K V] in
theorem mem_common (L : ι → Submodule K V) (I : Finset ι) (v : V) :
    v ∈ common L I ↔ ∀ i ∈ I, v ∈ L i := by
  simp only [common, Submodule.mem_iInf]

omit [DecidableEq ι] [FiniteDimensional K V] in
theorem common_empty (L : ι → Submodule K V) : common L ∅ = ⊤ := by
  ext x
  simp [mem_common]

omit [FiniteDimensional K V] in
theorem common_insert (L : ι → Submodule K V) (I : Finset ι) (i : ι) :
    common L (insert i I) = common L I ⊓ L i := by
  ext x
  simp [mem_common, and_comm]

def zerosOn (r : ∀ i, V →ₗ[K] S i) (J : Finset ι) : Submodule K V :=
  common (fun i => ker (r i)) J

def accepted (r : ∀ i, V →ₗ[K] S i) (W : ∀ i, Submodule K (S i)) (I : Finset ι) :
    Submodule K V :=
  common (fun i => (W i).comap (r i)) I

def outerCount (r : ∀ i, V →ₗ[K] S i) (J : Finset ι) : ℤ :=
  finrank K (zerosOn r J)

def restrictedCount (r : ∀ i, V →ₗ[K] S i) (W : ∀ i, Submodule K (S i))
    (I J : Finset ι) : ℤ :=
  finrank K (accepted r W I ⊓ zerosOn r J : Submodule K V)

omit [∀ i, FiniteDimensional K (S i)] [FiniteDimensional K V] in
theorem update_preserves (r : ∀ i, V →ₗ[K] S i) (W : ∀ i, Submodule K (S i))
    {I : Finset ι} {i : ι} (hi : i ∉ I) (U : Submodule K (S i)) :
    accepted r (Function.update W i U) I = accepted r W I := by
  ext x
  simp only [accepted, mem_common, Submodule.mem_comap]
  exact forall_congr' fun j => forall_congr' fun hj => by
    have h : j ≠ i := fun e => hi (e ▸ hj)
    rw [Function.update_of_ne h]

theorem step_positions (r : ∀ i, V →ₗ[K] S i) (W : ∀ i, Submodule K (S i))
    (I J : Finset ι) (i : ι) :
    let X := accepted r W I ⊓ zerosOn r J
    let next := max (restrictedCount r W I J - (codim (W i) : ℤ))
      (restrictedCount r W I (insert i J))
    next ≤ restrictedCount r W (insert i I) J ∧
    (restrictedCount r W (insert i I) J = next ↔ transverse (X.map (r i)) (W i)) := by
  dsimp only
  let X := accepted r W I ⊓ zerosOn r J
  have a : accepted r W (insert i I) ⊓ zerosOn r J =
      X ⊓ (W i).comap (r i) := by
    simp only [X, accepted, common_insert]
    exact inf_right_comm _ _ _
  have b : accepted r W I ⊓ zerosOn r (insert i J) = X ⊓ ker (r i) := by
    simp only [X, zerosOn, common_insert, inf_assoc]
  unfold restrictedCount
  rw [a,b]
  have t := step_iff (r i) X (W i)
  dsimp only at t
  change max ((finrank K X : ℤ) - _) _ ≤ _ ∧
    (_ = max ((finrank K X : ℤ) - _) _ ↔ transverse (X.map (r i)) (W i))
  constructor
  · have ub := t.1
    omega
  constructor
  · intro h
    apply t.2.mp
    omega
  · intro h
    exact step_signed (r i) X (W i) h

/-- All corner terms are lower bounds, without any genericity assumption. -/
theorem every_position (r : ∀ i, V →ₗ[K] S i) (W : ∀ i, Submodule K (S i))
    (I J : Finset ι) :
    ∀ A ⊆ I, outerCount r (J ∪ A) - ∑ j ∈ I \ A, (codim (W j) : ℤ)
      ≤ restrictedCount r W I J := by
  induction I using Finset.induction_on generalizing J with
  | empty =>
    have e : restrictedCount r W ∅ J = outerCount r J := by
      unfold restrictedCount accepted outerCount
      rw [common_empty, top_inf_eq]
    rw [e]
    exact (best_empty (outerCount r) (fun j => (codim (W j) : ℤ)) J).1
  | @insert i I hi ih =>
    intro A hA
    exact le_trans (corner_upper (cost := fun j => (codim (W j) : ℤ))
      hi (ih J) (ih (insert i J)) A hA) (step_positions r W I J i).1

/-- Finite test property of a family. Concrete binary forms still require the
    geometric transversality calculation of Lemma 2.4. -/
def selects (D : ∀ i, Set (Submodule K (S i))) (c : ι → ℕ) (i : ι) : Prop :=
  ∀ T : Finset ι → Submodule K (S i), ∃ U ∈ D i, codim U = c i ∧
    ∀ J, transverse (T J) U

/-- Realize all maxima with a single choice of traces, including the auxiliary
    tests on the full kernels of any remaining subset. -/
theorem joint_corners (r : ∀ i, V →ₗ[K] S i) (D : ∀ i, Set (Submodule K (S i)))
    (c : ι → ℕ) (I : Finset ι) (h : ∀ i ∈ I, selects D c i) :
    ∃ W : ∀ i, Submodule K (S i),
      (∀ i ∈ I, W i ∈ D i ∧ codim (W i) = c i) ∧
      ∀ J, bestCorner (outerCount r) (fun i => (c i : ℤ)) I J (restrictedCount r W I J) := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ⊥, by simp, ?_⟩
    intro J
    have e : restrictedCount r (fun _ => ⊥) ∅ J = outerCount r J := by
      unfold restrictedCount accepted outerCount
      rw [common_empty, top_inf_eq]
    rw [e]
    exact best_empty _ _ _
  | @insert i I hi ih =>
    obtain ⟨W, good, best⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    let T := fun J => (accepted r W I ⊓ zerosOn r J : Submodule K V).map (r i)
    obtain ⟨U,hu,hc,ht⟩ := h i (Finset.mem_insert_self i I) T
    let W' := Function.update W i U
    have eu : W' i = U := Function.update_self i U W
    have ep : accepted r W' I = accepted r W I := update_preserves r W hi U
    have ec (J) : restrictedCount r W' I J = restrictedCount r W I J := by
      unfold restrictedCount
      rw [ep]
    refine ⟨W', ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with e|hj
      · subst j
        rw [eu]
        exact ⟨hu,hc⟩
      · have ne : j ≠ i := fun eq => hi (eq ▸ hj)
        simpa only [W', Function.update_of_ne ne] using good j hj
    · intro J
      have step := (step_positions r W' I J i).2.mpr (by
        rw [ep, eu]
        exact ht J)
      rw [ec, ec, eu, hc] at step
      rw [step]
      exact best_insert hi (best J) (best (insert i J))

/-- Lemma 2.5 in attainable-family form, with a finite label type. -/
theorem independent_restrictions [Fintype ι] (r : ∀ i, V →ₗ[K] S i)
    (D : ∀ i, Set (Submodule K (S i))) (c : ι → ℕ) (h : ∀ i, selects D c i) :
    ∃ W : ∀ i, Submodule K (S i),
      (∀ i, W i ∈ D i ∧ codim (W i) = c i) ∧
      bestCorner (outerCount r) (fun i => (c i : ℤ)) Finset.univ ∅
        (finrank K (accepted r W Finset.univ) : ℤ) := by
  obtain ⟨W, hw, hW⟩ := joint_corners r D c Finset.univ (fun i _ => h i)
  refine ⟨W, fun i => hw i (Finset.mem_univ i), ?_⟩
  have h0 := hW ∅
  unfold restrictedCount zerosOn at h0
  rw [common_empty, inf_top_eq] at h0
  exact h0

end
end BiranII
