import BiranIIRenameCone

/-! A one-leaf configuration is an exact seed in every degree. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable (K : Type*) [Field K] {d k : ℕ}

theorem low_onto (h : k ≤ d) : Function.Surjective (lowPart K d k) := by
  intro y
  refine ⟨lowPart K k d y,?_⟩
  funext i
  exact (layer_in (lowPart K k d y) ⟨i.val,lt_of_lt_of_le i.isLt h⟩).trans (layer_in y i)

theorem low_into (h : d ≤ k) : Function.Injective (lowPart K d k) := by
  intro x y g
  funext i
  exact (layer_in x i).symm.trans ((congrFun g
    ⟨i.val,lt_of_lt_of_le i.isLt h⟩).trans (layer_in y i))

theorem singleton_kernel [Infinite K] (n : Unit → ℕ) (d : ℕ) :
    ker (atSites n (fun _ => (0 : K × K)) d) = ker (lowPart K d (n ())) := by
  ext x
  rw [mem_ker,mem_ker,funext_iff]
  simp only [atSites,pi_apply,jet_origin,Pi.zero_apply]
  exact ⟨fun h => h (),fun h i => by cases i;exact h⟩

theorem singleton_exact [CharZero K] (n : Unit → ℕ) (d : ℕ) :
    genericExact K n d := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  apply generic_of_one _ (fun _ => 0)
  rw [planeExact,planeDim,singleton_kernel,jetLength]
  simp only [Fintype.sum_unique,show (default : Unit) = () from rfl]
  rcases le_total (n ()) d with e|e
  · have h := (lowPart K d (n ())).finrank_range_add_finrank_ker
    rw [range_eq_top.mpr (low_onto K e),finrank_top,lower_dimension,lower_dimension] at h
    omega
  · rw [ker_eq_bot.mpr (low_into K e),finrank_bot]
    have h := LinearMap.finrank_le_finrank_of_injective (low_into K e)
    rw [lower_dimension,lower_dimension] at h
    omega

end
end BiranII
