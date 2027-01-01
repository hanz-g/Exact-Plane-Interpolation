import EPIEllipticBinaryMarkedHalf

/-! Reflection about any point preserves the vanishing moments through a fixed degree. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {L P : (PowerSeries K)ˣ} {i : Fin (n+1)} {v : ℤ}
variable {k : ℕ} {u : ℤ → K}

def Silent (N : ℤ) (m : ℕ) (u : ℤ → K) : Prop :=
  ∀ k : ℕ, k < m → HasSum (fun v => ((v+N:ℤ):K)^k * u v) 0

theorem Silent.shift (z : Silent N m u) (c : K) (l : k < m) :
    HasSum (fun v => (c-((v+N:ℤ):K))^k * u v) 0 := by
  induction k generalizing u m with
  | zero => simpa only [pow_zero] using z 0 l
  | succ k ih =>
    have t : Silent N (m-1) (fun v => ((v+N:ℤ):K) * u v) := by
      intro j hj
      apply (z (j+1) (by omega)).congr_fun
      intro v
      rw [pow_succ,mul_assoc]
    have a := ((ih z (by omega)).mul_left c).sub (ih t (by omega))
    rw [mul_zero,sub_zero] at a
    apply a.congr_fun
    intro v
    rw [pow_succ]
    ring

theorem Silent.reflect (z : Silent N m u) :
    Silent N m (fun v => u (-v)) := by
  intro k l
  apply (Equiv.neg ℤ).hasSum_iff.mp
  apply (z.shift (2*N) l).congr_fun
  intro v
  simp only [Function.comp_apply,Equiv.neg_apply,neg_neg,Int.cast_add,Int.cast_neg]
  ring

end
end EPI.Elliptic.Binary
