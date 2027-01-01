import EPIEllipticBinaryGaugeShift

/-! A coefficient recurrence on the original multiplicative coordinate implies Base, without choosing a gauge separately on the two parities. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}



variable {x : ℤ}


def Reversal (x : ℤ) (R : L₀ˣ) (A : Fin (n+1) → ℤ → L₀) : Prop :=
  ∀ (i : Fin (n+1)) (j : ℤ), A i.rev (j+i.val-x) =
    (-1:L₀)^n * R.val * ((parameter K).val^(4*((n:ℤ)-2*x)*n:ℤ))^j * A i j

theorem Reversal.base (a : Reversal x R A) :
    Base ((n:ℤ)-2*x) ((n:ℤ)-x) R (doubleIndex ((n:ℤ)-2*x) ((n:ℤ)-x) A) := by
  let h := (n:ℤ)-2*x
  let N := (n:ℤ)-x
  change Base h N R (doubleIndex h N A)
  refine ⟨fun i v w => by rw [doubleIndex,ite_eq_right w],?_⟩
  intro i v
  have e : 2*N = n+h := by dsimp [h,N];omega
  have b : (i.rev.val : ℤ)+i.val = n := by rw [Fin.val_rev];omega
  have f : Even (v+h+N-i.rev.val) ↔ Even (v+N-i.val) := by
    rw [Int.even_iff,Int.even_iff]
    omega
  by_cases w : Even (v+N-i.val)
  · have c : (v+h+N-i.rev.val)/2 = (v+N-i.val)/2+i.val-x := by
      dsimp [h,N];omega
    rw [doubleIndex,doubleIndex,ite_eq_left (f.mpr w),ite_eq_left w,c,a i]
    exact gauge_shift i v e w _ _
  rw [doubleIndex,doubleIndex,ite_eq_right (mt f.mp w),ite_eq_right w,mul_zero]

end
end EPI.Elliptic.Binary
