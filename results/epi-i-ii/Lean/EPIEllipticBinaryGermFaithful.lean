import EPIEllipticBinaryMomentSeparation

/-! All logarithmic jets at one point recover the full coefficient sequence. -/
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
variable {Z : Fin 2 → ℤ → LaurentSeries K}

theorem Expansion.unique [CharZero K] {P : L₀ˣ} {B : Fin (n+1) → ℤ → LaurentSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    (a : Expansion N P A U) (b : Expansion N P B U) : A = B := by
  funext i d
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp ?_).resolve_left (zpow_ne_zero (d+N) P.ne_zero)
  apply separate_moments N (fun v => P.val^(v+N) * (A i v - B i v)) _ d
  intro k
  have t := ((a i k).sub (b i k)).mul_right (k.factorial : L₀)
  rw [sub_self,zero_mul] at t
  apply t.congr_fun
  intro v
  rw [moment]
  have f : (k.factorial : L₀) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

end
end EPI.Elliptic.Binary
