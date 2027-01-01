import EPIPaperIActualInitialWeightIdealColon

/-! Lifting a homogeneous class inside one block uses no regularity. The boundary r = ν changes the block and is excluded. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open RingTheory.Sequence
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] (x t : R)

/-- The next ideal as an honest submodule of the current numerator. -/
def initialWeightIdealLayerKernel (ν w : ℕ) : Submodule R (initialWeightIdeal x t ν w) :=
  Submodule.comap (initialWeightIdeal x t ν w).subtype
    (initialWeightIdeal x t ν (w+1) : Submodule R R)

theorem initialWeightIdealLayerKernel_mem (ν w : ℕ) (b : initialWeightIdeal x t ν w) :
    b ∈ initialWeightIdealLayerKernel x t ν w ↔ (b : R) ∈ initialWeightIdeal x t ν (w+1) :=
  Iff.rfl

theorem initialWeightIdeal_remainder_shift_lift (ν m r : ℕ) (hr : r < ν)
    (b : R) (hb : b ∈ initialWeightIdeal x t ν (ν*m+r)) :
    ∃ a ∈ initialWeightIdeal x t ν (ν*m),
      b - t^r*a ∈ initialWeightIdeal x t ν (ν*m+r+1) := by
  rw [weight_block x t ν m r hr.le,Ideal.span_insert,← Ideal.add_eq_sup,add_mul,
    Ideal.add_eq_sup] at hb
  obtain ⟨y,h,a,k,u⟩ := Submodule.mem_sup.mp hb
  obtain ⟨z,e,rfl⟩ := Ideal.mem_span_singleton_mul.mp k
  refine ⟨z,by rwa [initialWeightIdeal_block_power_eq],?_⟩
  rw [← u,add_sub_cancel_right,add_assoc,weight_block x t ν m (r+1) hr,
    Ideal.span_insert,← Ideal.add_eq_sup,add_mul,Ideal.add_eq_sup]
  exact Submodule.mem_sup_left h

end EPIPaperI.ActualInitialWeightIdeals
