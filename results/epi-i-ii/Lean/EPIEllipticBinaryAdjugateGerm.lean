import EPIEllipticBinaryAdjustedKernel
import EPIEllipticBinaryAdjugateRecurrence

/-! Use the one-variable recurrence to evaluate the adjugate simultaneously in the base and fibre parameters. -/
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
variable [CharZero K]
variable {P : (LaurentSeries K)ˣ} {ξ : PowerSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    {Y : PowerSeries (PowerSeries (LaurentSeries K))}
open Matrix
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} {l : ℕ → ℤ} (s : Torus K D)


open scoped Classical

local notation "L₁" => PowerSeries L₀
local notation "L₂" => PowerSeries (PowerSeries L₀)


def unfolded (s : Torus K D) (A : Fin (n+1) → ℤ → L₀) : L₂ :=
  let h := (n:ℤ)-2*(numbers D).x
  let N := (n:ℤ)-(numbers D).x
  let W := wave N s.root (doubleIndex h N A)
  ∑ i, C (W i) * PowerSeries.map (C : L₀ →+* L₁) (basisTerm s.trace (step n h) i)

omit [CharZero K] in
theorem unfolded_at (i : Fin (n+1)) :
    coeff i (unfolded s A) =
      substitute s.trace (step n ((n:ℤ)-2*(numbers D).x))
        (wave ((n:ℤ)-(numbers D).x) s.root
          (doubleIndex ((n:ℤ)-2*(numbers D).x) ((n:ℤ)-(numbers D).x) A)) i := by
  simp only [unfolded,map_sum,coeff_C_mul,coeff_map,substitute]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem reversal_zero (b : Balanced n ((n:ℤ)-2*(numbers D).x) l) (p : 0 < n)
    (d : UnitTest s n l) (w : Reversal (numbers D).x (unitMap (includePS K) (s.rho n)) A)
    (f : FlatJet n l (fun i => coeff i (unfolded s A))) : A = 0 := by
  let h := (n:ℤ)-2*(numbers D).x
  let N := (n:ℤ)-(numbers D).x
  let x : univariate s n := ⟨doubleIndex h N A,w.base⟩
  have k : x = 0 := by
    apply binary_kernel s b p d
    intro i j e
    have a := f i (Nat.le_of_lt_succ i.isLt) j e
    change coeff j (coeff i (unfolded s A)) = 0 at a
    rw [unfolded_at s i] at a
    exact a
  apply double_injective h N
  calc
    doubleIndex h N A = 0 := by
      have z := congrArg (fun v : univariate s n => v.val) k
      exact z
    _ = _ := by funext i v; simp [doubleIndex]

end
end EPI.Elliptic.Binary
