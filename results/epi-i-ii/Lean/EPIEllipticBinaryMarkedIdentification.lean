import EPIEllipticBinaryWaveEquality

/-! The scalar Laurent family gives precisely the binary form in the two marked coordinates used by the existing rank theorem. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable [CharZero K]
variable {P : (LaurentSeries K)ˣ} {ξ : PowerSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    {Y : PowerSeries (PowerSeries (LaurentSeries K))}
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} {l : ℕ → ℤ} (s : Torus K D)


open scoped Classical


open EPI.Elliptic.TateLine (Germ Centre BinaryKernel ScalarKernel)
open EPI.Elliptic.Homogeneous (form)
variable {u : P₀ˣ}


theorem unfolded_form (g : ∀ i, Germ (s.root^2) 2 (A i) (U i)) :
    unfolded s A = form C U (firstChart s.trace (step n ((n:ℤ)-2*(numbers D).x)))
      (secondChart s.trace ((n:ℤ)-2*(numbers D).x) n s.root) := by
  simp only [unfolded,form,firstChart,secondChart,basisTerm,map_mul,map_pow,Fin.val_rev,Nat.succ_sub_succ_eq_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wave_germ _ _ i (g i),map_mul,map_pow,mul_pow]
  ring

theorem binary_comparison (b : Balanced n ((n:ℤ)-2*(numbers D).x) l) (p : 0 < n)
    (d : UnitTest s n l) :
    BinaryKernel (nome K (step n ((n:ℤ)-2*(numbers D).x))) (s.root^2)
      (unitMap (includePS K) (s.rho n)) n (numbers D).x l
      (firstChart s.trace (step n ((n:ℤ)-2*(numbers D).x)))
      (secondChart s.trace ((n:ℤ)-2*(numbers D).x) n s.root) := by
  intro A V h g f
  apply reversal_zero s b p d
  · intro i j
    specialize h i j
    rw [nome,Units.val_zpow_eq_zpow_val,step_cast b,
       ← mul_assoc (4:ℤ)] at h
    exact h
  rw [unfolded_form s g]
  exact f

end
end EPI.Elliptic.Binary
