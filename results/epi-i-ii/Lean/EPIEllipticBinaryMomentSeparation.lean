import EPIEllipticBinaryReadLaurent

/-! Discrete moments at each Laurent precision separate arbitrary convergent families. -/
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

theorem separate_moments [CharZero K] (N : ℤ) (u : ℤ → L₀)
    (z : ∀ k : ℕ, HasSum (fun i : ℤ => ((i+N:ℤ):L₀)^k * u i) 0) :
    ∀ d, u d = 0 := by
  intro d
  apply HahnSeries.ext
  funext r
  rw [HahnSeries.coeff_zero]
  apply discrete_moments N (fun i => readCoeff K r (u i)) _ d
  intro k
  have t := (z k).map (readCoeff K r) (read_continuous r)
  rw [map_zero] at t
  apply t.congr_fun
  intro i
  have y := map_zsmul (readCoeff K r) ((i+N)^k) (u i)
  simpa only [Function.comp_apply,zsmul_eq_mul,Int.cast_pow] using y.symm

end
end EPI.Elliptic.Binary
