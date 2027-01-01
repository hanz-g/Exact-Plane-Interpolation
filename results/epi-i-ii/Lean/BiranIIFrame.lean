import BiranIILine

/-! Explicit polynomial normalizations of the two osculating frames. -/
namespace BiranII
open Module Polynomial
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def dilate (n : ℕ) (t : K) (ht : t ≠ 0) : (Fin n → K) ≃ₗ[K] (Fin n → K) where
  toFun x i := t ^ i.val * x i
  invFun x i := (t ^ i.val)⁻¹ * x i
  left_inv x := funext fun i => inv_mul_cancel_left₀ (pow_ne_zero i.val ht) (x i)
  right_inv x := funext fun i => mul_inv_cancel_left₀ (pow_ne_zero i.val ht) (x i)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

def flipLine (K : Type*) [Field K] (n : ℕ) : (Fin n → K) ≃ₗ[K] (Fin n → K) where
  toFun x i := x i.rev
  invFun x i := x i.rev
  left_inv x := funext fun i => congrArg x (Fin.rev_rev i)
  right_inv x := funext fun i => congrArg x (Fin.rev_rev i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def frameColumn (x : Fin n → K) (i j : Fin n) : K[X] :=
  X ^ (j.val - i.val) * C (x j)

theorem frame_at_zero (x : Fin n → K) (i : Fin n) (hi : x i = 1)
    (hz : ∀ j : Fin n, j.val < i.val → x j = 0) (j : Fin n) :
    (frameColumn x i j).eval 0 = if j = i then 1 else 0 := by
  simp only [frameColumn,eval_mul,eval_pow,eval_X,eval_C]
  rcases lt_trichotomy j.val i.val with h|h|h
  · rw [hz j h, mul_zero, ite_eq_right (by omega)]
  · have eq := Fin.ext h
    simp [eq,hi]
  · rw [zero_pow (by omega),zero_mul,ite_eq_right (by omega)]

theorem frame_at_unit (x : Fin n → K) (i : Fin n)
    (hz : ∀ j : Fin n, j.val < i.val → x j = 0) {t : K} (ht : t ≠ 0) :
    (fun j => (frameColumn x i j).eval t) =
    (t ^ i.val)⁻¹ • dilate n t ht x := by
  funext j
  change _ = (t ^ i.val)⁻¹ * (t ^ j.val * x j)
  simp only [frameColumn, eval_mul, eval_pow, eval_X, eval_C]
  rcases lt_or_ge j.val i.val with h|h
  · simp [hz j h]
  · rw [pow_sub₀ _ ht h]
    ac_rfl

theorem low_column (U : Submodule K (Fin n → K)) (h : ordinaryZero U)
    (i : Fin n) (hi : i.val < finrank K U) :
    ∃ p : Fin n → K[X], (∀ j, (p j).eval 0 = if j = i then 1 else 0) ∧
      ∀ t, ∀ ht : t ≠ 0, (fun j => (p j).eval t) ∈ U.map (dilate n t ht).toLinearMap := by
  obtain ⟨x,hx,hi',hz⟩ := pivot_vector U h i hi
  refine ⟨frameColumn x i, frame_at_zero x i hi' hz, ?_⟩
  intro t ht
  rw [frame_at_unit x i hz ht]
  exact Submodule.smul_mem _ _ (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

theorem high_column (U : Submodule K (Fin n → K)) (h : ordinaryZero U)
    (i : Fin n) (hi : i.rev.val < finrank K U) :
    ∃ p : Fin n → K[X], (∀ j, (p j).eval 0 = if j = i then 1 else 0) ∧
      ∀ t, ∀ ht : t ≠ 0, (fun j => (p j).eval t) ∈
        U.map ((dilate n t ht).trans (flipLine K n)).toLinearMap := by
  obtain ⟨p,hp,hv⟩ := low_column U h i.rev hi
  refine ⟨fun j => p j.rev, ?_, ?_⟩
  · intro j
    simp only [hp,Fin.rev_inj]
  · intro t ht
    obtain ⟨x,hx,e⟩ := hv t ht
    exact Submodule.mem_map.mpr ⟨x,hx,congrArg (flipLine K n) e⟩

end
end BiranII
