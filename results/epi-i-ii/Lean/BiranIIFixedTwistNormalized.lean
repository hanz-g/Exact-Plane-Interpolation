import BiranIIFixedTwistLoss
import BiranIIExhaust
import BiranIIShiftedRows
import BiranIIRowFamily

/-! A single normalized family at several centres. The symbol cutoff
is chosen from the inner maps and does not depend on the twists. -/
namespace BiranII.FixedTwist
open Module LinearMap
set_option autoImplicit false
noncomputable section
variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {Z : ι → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)]
  (F : ι → ∀ j, V →ₗ[K] Layer K j) (J : ∀ i j, Layer K j →ₗ[K] Z i)
  (g : ι → ∀ j, Layer K j ≃ₗ[K] Layer K j) (q : ι → ℕ)

def full (d : ℕ) : V →ₗ[K] (∀ i, Z i) :=
  LinearMap.pi fun i => turnSeries (F i) (J i) (g i) d

def divided (d : ℕ) : V →ₗ[K] (∀ i, ∀ j : Fin (q i), Z i ⧸ previous (J i) j.val) :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    (previous (J i) j.val).mkQ.comp (turnSeries (F i) (J i) (g i) (d+j.val))

def complete : Prop := ∀ i j, previous (J i) j ≤ previous (J i) (q i)

theorem choose_cutoff [∀ i, FiniteDimensional K (Z i)] : ∃ q, complete J q := by
  choose d hd using fun i => previous_stable (J i)
  exact ⟨d,hd⟩

theorem divided_kernel (hq : complete J q) :
    ker (divided F J g q 0) = limitSpace F (fun i => movedKernel (J i) (g i)) := by
  have entry (x : V) (i : ι) (j : Fin (q i)) :
      divided F J g q 0 x i j = layerTest (F i) (J i) (g i) j.val x := by
    change (previous (J i) j.val).mkQ (turnSeries (F i) (J i) (g i) (0+j.val) x) = _
    rw [zero_add]
    rfl
  ext x
  constructor
  · intro hx i j
    apply (layer_condition (F i) (J i) (g i) j x).mp
    rcases lt_or_ge j (q i) with h|h
    · exact (entry x i ⟨j,h⟩).symm.trans (congrFun (congrFun (mem_ker.mp hx) i) ⟨j,h⟩)
    · rw [layerTest,comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      apply previous_mono (J i) h
      apply hq i (j+1)
      exact previous_le (J i) j.lt_succ_self (mem_range_self (J i j) _)
  · intro hx
    apply mem_ker.mpr
    funext i j
    rw [entry]
    exact (layer_condition (F i) (J i) (g i) j.val x).mpr (hx i j.val)

variable [Fintype ι] [FiniteDimensional K V] (L : Type*) [Field L]
  [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]

theorem divided_bound (hq : complete J q) :
    finrank L (ker (genericMap L (full F J g))) + firstRank (divided F J g q) ≤
      finrank K (limitSpace F (fun i => movedKernel (J i) (g i))) := by
  rw [← divided_kernel F J g q hq]
  refine le_trans (Nat.add_le_add_right (Submodule.finrank_mono ?_) _)
    (first_obstruction L (divided F J g q))
  let H := fun i => turnSeries (F i) (J i) (g i)
  refine stacked_kernel L (full F J g) (fun i d => LinearMap.pi fun j : Fin (q i) =>
      (previous (J i) j.val).mkQ.comp (H i (d+j.val))) ?_
  intro i
  have r : ker (genericMap L (full F J g)) ≤ ker (genericMap L (H i)) :=
    fun x hx => mem_ker.mpr ((rows_family_iff L (full F J g) x).mp (mem_ker.mp hx) i)
  refine le_trans r (stacked_kernel L (H i) (fun (j : Fin (q i)) d =>
    (previous (J i) j.val).mkQ.comp (H i (d+j.val))) ?_)
  intro j
  exact shifted_row_kernel L (H i) _ (fun _ h => turn_earlier (F i) (J i) (g i) h)

end
end BiranII.FixedTwist
