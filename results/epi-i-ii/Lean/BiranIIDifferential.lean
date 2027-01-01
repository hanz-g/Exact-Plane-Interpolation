import BiranIIGraded
import Mathlib.RingTheory.PowerSeries.Basic

/-! Formal directional differentiation over a characteristic-zero field.
    Only the ordinary product rule is used. -/
namespace BiranII
open Module
noncomputable section
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

def derivationRule (D : Module.End K A) : Prop :=
  ∀ a b : A, D (a*b) = D a * b + a * D b

theorem pascal_sum (f : ℕ → ℕ → A) (r : ℕ) :
    (∑ i ∈ Finset.range (r+1), r.choose i • (f (i+1) (r-i) + f i (r-i+1))) =
    ∑ i ∈ Finset.range (r+2), (r+1).choose i • f i (r+1-i) := by
  simp only [smul_add,Finset.sum_add_distrib]
  have a : (∑ i ∈ Finset.range (r+1), r.choose i • f i (r-i+1)) =
      ∑ i ∈ Finset.range (r+2), r.choose i • f i (r+1-i) := by
    rw [Finset.sum_range_succ _ (r+1), Nat.choose_eq_zero_of_lt (by omega : r < r+1),
      zero_smul,add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [show r+1-i = r-i+1 by omega]
  rw [a,Finset.sum_range_succ' (fun i => r.choose i • f i (r+1-i)) (r+1),
    Finset.sum_range_succ' (fun i => (r+1).choose i • f i (r+1-i)) (r+1),
    ← add_assoc,← Finset.sum_add_distrib,Nat.choose_zero_right,Nat.choose_zero_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.choose_succ_succ,add_smul,Nat.add_sub_add_right]

theorem iterated_rule (D : Module.End K A) (h : derivationRule D) (a b : A) (r : ℕ) :
    (D^r) (a*b) = ∑ i ∈ Finset.range (r+1), r.choose i • ((D^i) a * (D^(r-i)) b) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_sum]
    refine Eq.trans ?_ (pascal_sum (fun i j => (D^i) a * (D^j) b) r)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_nsmul,h,pow_succ' D i,pow_succ' D (r-i)]
    rfl

end
end BiranII
