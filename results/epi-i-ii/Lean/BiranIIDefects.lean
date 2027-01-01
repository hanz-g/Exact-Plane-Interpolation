import BiranIICentral

/-! The signed defect identity in (3.1) and the critical-corner criterion (3.2).
    In particular a is not a truncated natural subtraction. -/
namespace BiranII
open Module LinearMap
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def corner (H : Finset ι → ℤ) (c : ι → ℤ) (J : Finset ι) : ℤ :=
  H J - ∑ i ∈ Finset.univ \ J, c i

def defects (H : Finset ι → ℤ) (a β γ : ι → ℤ) (J : Finset ι) : ℤ :=
  corner H a J + (∑ i ∈ J, β i) + ∑ i ∈ Finset.univ \ J, γ i

def maximumAt (F : Finset ι → ℤ) (u : ℤ) : Prop :=
  (∀ J, F J ≤ u) ∧ ∃ J, F J = u

theorem corner_formula (H : Finset ι → ℤ) (c : ι → ℤ) (J : Finset ι) :
    corner H c J = H J + (∑ i ∈ J, c i) - ∑ i, c i := by
  have h := Finset.sum_sdiff (f := c) (Finset.subset_univ J)
  unfold corner
  omega

theorem defect_formula (H : Finset ι → ℤ) {c a β γ : ι → ℤ}
    (h : ∀ i, c i = a i + β i - γ i) (J : Finset ι) :
    defects H a β γ J = (∑ i, β i) + corner H c J := by
  have hβ := Finset.sum_sdiff (f := β) (Finset.subset_univ J)
  unfold defects corner
  rw [funext h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  omega

theorem best_iff {H : Finset ι → ℤ} {c : ι → ℤ} {u : ℤ} :
    bestCorner H c Finset.univ ∅ u ↔ maximumAt (corner H c) u := by
  simp only [bestCorner, corner, maximumAt, Finset.empty_union, Finset.subset_univ,
    forall_true_left, true_and]

theorem defect_max {H : Finset ι → ℤ} {c a β γ : ι → ℤ} {u : ℤ}
    (h : ∀ i, c i = a i + β i - γ i) (b : bestCorner H c Finset.univ ∅ (u - ∑ i, β i)) :
    maximumAt (defects H a β γ) u := by
  obtain ⟨bound,J,eq⟩ := best_iff.mp b
  constructor
  · intro A
    rw [defect_formula H h A]
    have t := bound A
    omega
  · refine ⟨J, ?_⟩
    rw [defect_formula H h J]
    omega

/-- The no-defect test needs only the lower Euler bound for the empty corner. -/
theorem corner_exact_iff {H : Finset ι → ℤ} {a : ι → ℤ} {χ u : ℤ}
    (best : maximumAt (corner H a) u) (hu : 0 ≤ u)
    (rr : χ + ∑ i, a i ≤ H ∅) :
    u = max χ 0 ↔ ∀ J, H J ≤ max χ 0 + ∑ i ∈ Finset.univ \ J, a i := by
  obtain ⟨bound,K,eq⟩ := best
  constructor
  · intro he J
    have ht := bound J
    unfold corner at ht
    omega
  · intro h
    have ht := h K
    have b := bound ∅
    simp only [corner, Finset.sdiff_empty] at b
    unfold corner at eq
    omega

def outerEuler (χ : ℤ) (k : ι → ℕ) (a : ι → ℤ) (J : Finset ι) : ℤ :=
  χ + (∑ i ∈ Finset.univ \ J, a i) - ∑ i ∈ J, ((k i : ℤ) + 1 - a i)

theorem all_outer_exact {H : Finset ι → ℤ} {k T : ι → ℕ} {a : ι → ℤ} {χ u : ℤ}
    (hc : ∀ i, critical (T i) (k i)) (ha : ∀ i, a i = (T i : ℤ) - tri (k i))
    (best : maximumAt (corner H a) u) (hu : 0 ≤ u)
    (h : ∀ J, H J = max (outerEuler χ k a J) 0) :
    u = max χ 0 := by
  have h0 := h ∅
  simp only [outerEuler, Finset.sdiff_empty, Finset.sum_empty, sub_zero] at h0
  apply (corner_exact_iff best hu (χ := χ) (by omega)).mpr
  intro J
  have a0 (i : ι) : 0 ≤ a i := by
    have htc := (hc i).1
    rw [ha]
    omega
  have b0 (i : ι) : 0 ≤ (k i : ℤ) + 1 - a i := by
    have htc := (hc i).2
    rw [tri_step] at htc
    rw [ha]
    omega
  have ha0 : 0 ≤ ∑ i ∈ Finset.univ \ J, a i := Finset.sum_nonneg fun i _ => a0 i
  have hb0 : 0 ≤ ∑ i ∈ J, ((k i : ℤ) + 1 - a i) := Finset.sum_nonneg fun i _ => b0 i
  rw [h J]
  unfold outerEuler
  omega

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {S B : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)] [∀ i, FiniteDimensional K (B i)]
  [∀ i, FiniteDimensional K (S i)]

theorem simultaneous_defects (r : ∀ i, V →ₗ[K] S i) (D : ∀ i, Set (B i →ₗ[K] S i))
    (c k T γ : ι → ℕ) (h : ∀ i, selects (traceImages D) c i)
    (hs : ∀ i, finrank K (S i) = k i + 1)
    (hw : ∀ i, (finrank K (B i) : ℤ) = (tri (k i + 1) : ℤ) - T i + γ i) :
    ∃ s : ∀ i, B i →ₗ[K] S i,
      (∀ i, s i ∈ D i ∧ codim (range (s i)) = c i) ∧
      maximumAt (defects (outerCount r) (fun i => (T i : ℤ) - tri (k i))
        (fun i => (finrank K (ker (s i)) : ℤ)) (fun i => (γ i : ℤ)))
        (finrank K (multiSeam r s)) := by
  obtain ⟨s, good, best⟩ := central_attain r D c h
  refine ⟨s, good, defect_max ?_ best⟩
  intro i
  rw [← (good i).2]
  exact bubble_codim s k T γ hs hw i

end
end BiranII
