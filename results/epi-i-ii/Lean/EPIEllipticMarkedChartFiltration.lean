import EPIEllipticMarkedChartOrders

/-! Successive jumps in the order filtration give rank bounds without constructing coefficient matrices. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}

def cut (A : Submodule S (PowerSeries S)) (d : ℕ) : Submodule S (PowerSeries S) where
  carrier := {x | x ∈ A ∧ X^d ∣ x}
  add_mem' := fun h k => ⟨A.add_mem h.1 k.1,dvd_add h.2 k.2⟩
  zero_mem' := ⟨A.zero_mem,dvd_zero _⟩
  smul_mem' := fun t _ h => ⟨A.smul_mem t h.1,by
    rw [Algebra.smul_def]
    exact dvd_mul_of_dvd_right h.2 _⟩

def Occurs (A : Submodule S (PowerSeries S)) (d : ℕ) : Prop :=
  ∃ z ∈ A, AtOrder d z

theorem cut_le (A : Submodule S (PowerSeries S)) (d : ℕ) : cut A d ≤ A :=
  fun _ h => h.1

theorem Occurs.jump [Module.Finite S A] (h : Occurs A d) (l : d < e) :
    finrank S (cut A e) < finrank S (cut A d) := by
  have j := cut_le A d
  let _ := Module.Finite.of_injective (Submodule.inclusion j) (Submodule.inclusion_injective j)
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨fun _ t => ⟨t.1,(pow_dvd_pow X l.le).trans t.2⟩,fun r => ?_⟩
  obtain ⟨z,k,p⟩ := h
  exact p.strict ((pow_dvd_pow X l).trans (show X^e ∣ z from (r (show z ∈ cut A d from
    ⟨k,p.dvd⟩)).2))

theorem Occurs.bound [Module.Finite S A] (h : Occurs A d) :
    finrank S (cut A (d+1)) < finrank S A :=
  (h.jump (Nat.lt_succ_self _)).trans_le (Submodule.finrank_mono (cut_le A _))

end
end EPI.Elliptic.MarkedChart
