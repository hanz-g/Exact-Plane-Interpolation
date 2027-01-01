import EPIEllipticBinaryBase

/-! The vector recurrence and the two primitive columns produce the simultaneous translations of the paper. -/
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


theorem split_cost (e : 2*N = n+h) {v d : ℤ} (w : Even (v+N-d)) :
    h*n*(2*v+h) + h*n*(2*d+n) = 4*h*n*((v+N+d)/2) := by
  rw [Int.even_iff] at w
  have r : 2*((v+N+d)/2) = v+N+d := by omega
  linear_combination -h*(n:ℤ)*e - 2*h*(n:ℤ)*r

theorem Base.pack_translation (a : Base h N R A) (p : 0 < t) (s : (t:ℤ) = h*n)
    (e : 2*N = n+h) (v d : ℤ) :
    pack t A (v+h) (d+n) = R.val * ((parameter K).val ^ (4*h*n:ℤ)) ^
      ((v+N+d)/2) * pack t A v d := by
  by_cases w : Even (v+N-d)
  · rw [pack,pack,← Equiv.sum_comp (Fin.revPerm (n:=n+1)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.revPerm_apply,a.next,(paired p i).slide,s,← zpow_mul,← split_cost e w,
      zpow_add₀ (Units.ne_zero (parameter K))]
    ring
  rw [packed_parity a p _ _ (by rw [Int.even_iff] at w ⊢;omega),
    packed_parity a p _ _ w,mul_zero]

theorem Base.automorphic (a : Base h N R A) (p : 0 < t) (s : (t:ℤ) = h*n)
    (e : 2*N = n+h) : Automorphic n h N (parameter K) R (pack t A) :=
  ⟨packed_parity a p,packed_swap p,a.pack_translation p s e⟩

end
end EPI.Elliptic.Binary
