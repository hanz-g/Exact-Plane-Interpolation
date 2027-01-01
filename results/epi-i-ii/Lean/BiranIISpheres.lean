import BiranIICollapse

/-! Explicit coordinates on the positive unit locus, and the two
    inverse maps for replacing the last weight by a positive block. -/
namespace BiranII
noncomputable section
variable {α ι : Type*} [Fintype α] [Fintype ι]

def positiveSphere (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {v | (∀ i, 0 < v i) ∧ radius v = 1}

def insertBlock (w : α ⊕ Unit → ℝ) (b : ι → ℝ) : α ⊕ ι → ℝ :=
  Sum.elim (headBlock w) (w (Sum.inr ()) • b)

def peelBlock (v : α ⊕ ι → ℝ) := unitOrder (tailBlock v)

theorem radius_pos_one {x : ι → ℝ} (i : ι) (hx : 0 < x i) : 0 < radius x := by
  have h : 0 < (x i)^2 := sq_pos_of_pos hx
  exact Real.sqrt_pos.mpr (h.trans_le (Finset.single_le_sum
    (f := fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)))

theorem normalize_positive [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    unitOrder x ∈ positiveSphere ι := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := radius_pos_one i (hx i)
  exact ⟨fun j => div_pos (hx j) h,unit_order_norm x h⟩

omit [Fintype α] [Fintype ι] in
theorem inserted_tail (w : α ⊕ Unit → ℝ) (b : ι → ℝ) :
    tailBlock (insertBlock w b) = w (.inr ()) • b := rfl

omit [Fintype α] in
theorem inserted_norm {w : α ⊕ Unit → ℝ} {b : ι → ℝ}
    (hw : 0 < w (.inr ())) (hb : radius b = 1) :
    radius (tailBlock (insertBlock w b)) = w (.inr ()) := by
  rw [inserted_tail,radius_smul,abs_of_pos hw,hb,mul_one]

theorem inserted_positive {w : α ⊕ Unit → ℝ} {b : ι → ℝ}
    (hw : w ∈ positiveSphere _) (hb : b ∈ positiveSphere _) :
    insertBlock w b ∈ positiveSphere _ := by
  refine ⟨?_,?_⟩
  · rintro (i|i)
    · exact hw.1 (.inl i)
    · exact mul_pos (hw.1 (.inr ())) (hb.1 i)
  · apply (sq_eq_sq₀ (radius_nonneg _) zero_le_one).mp
    rw [split_radius,inserted_norm (hw.1 _) hb.2,← hw.2,outer_radius w]
    rfl

theorem collapse_insert {w : α ⊕ Unit → ℝ} {b : ι → ℝ}
    (hw : w ∈ positiveSphere _) (hb : b ∈ positiveSphere _) :
    collapse (insertBlock w b) = w := by
  funext i
  rcases i with i|i
  · rfl
  · cases i; exact inserted_norm (hw.1 _) hb.2

theorem peel_insert {w : α ⊕ Unit → ℝ} {b : ι → ℝ}
    (hw : w ∈ positiveSphere _) (hb : b ∈ positiveSphere _) :
    peelBlock (insertBlock w b) = b := by
  funext i
  rw [peelBlock,unitOrder,inserted_norm (hw.1 _) hb.2,inserted_tail,Pi.smul_apply,smul_eq_mul]
  exact mul_div_cancel_left₀ _ (hw.1 _).ne'

variable [Nonempty ι] {v : α ⊕ ι → ℝ}

omit [Fintype α] in
theorem positive_tail (hv : ∀ i, 0 < v i) : 0 < radius (tailBlock v) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact radius_pos_one i (hv (.inr i))

theorem positive_collapse (hv : v ∈ positiveSphere _) :
    collapse v ∈ positiveSphere _ := by
  refine ⟨?_,(collapse_radius v).trans hv.2⟩
  rintro (i|i)
  · exact hv.1 (.inl i)
  · exact positive_tail hv.1

omit [Fintype α] in
theorem insert_peel (hv : ∀ i, 0 < v i) :
    insertBlock (collapse v) (peelBlock v) = v := by
  funext i
  rcases i with i|i
  · rfl
  · exact congrFun (scale_unit_order _ (positive_tail hv)) i
end
end BiranII
