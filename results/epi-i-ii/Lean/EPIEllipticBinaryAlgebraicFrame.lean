import EPIEllipticBinaryNormalizeFrame

/-! Any actual comparison with the distinguished section and an invertible companion gives the finite frame test. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
open LinearMap Module
open scoped TensorProduct
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {D : Coble.Div} (s : Torus K D)

variable (p : 0 < n) (q : 0 < (n:ℤ)-2*(numbers D).x)

variable (c : RegularPeriod s n)

variable {a u v : PowerSeries S} {x y : Rows S n} {d : ℕ}

variable {B V : Type*} [Field B] [Algebra B S] [AddCommGroup V] [Module B V]

variable {δ δ' : PowerSeries S}

variable [CharZero K]

variable {r w : PowerSeries S}

theorem frame_of_columns (F : V →ₗ[B] Rows B n) {ι : Type*} (E : Module.Basis ι B V)
    (b : 0 < d) (l : ((n:ℤ)+1)/2-(numbers D).x ≤ d) (ha : constantCoeff a ≠ 0)
    (e : let U := markedWave s.pointRoot (step n ((n:ℤ)-2*(numbers D).x))
         let i := PowerSeries.map (algebraMap L₀ S) (U 0)
         let j := PowerSeries.map (algebraMap L₀ S) (U 1)
         constantCoeff (r*j-w*i) ≠ 0 ∧ ∀ x, ∃ y ∈ baseSpan s S n,
         Polynomial.C (X^d) ∣ plain y - twoForms a (form i j) (form r w) (overRows S (F x))) :
    FrameTest s S p q c d F E := by
  let t := step n ((n:ℤ)-2*(numbers D).x)
  let U := markedWave s.pointRoot t
  let j := PowerSeries.map (algebraMap L₀ S) (U 1)
  have z : constantCoeff j ≠ 0 := by
    have h : 0 < t := Nat.mul_pos (by omega) p
    rw [show j = PowerSeries.map (algebraMap L₀ S) (U 1) from rfl,
      ← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]
    exact (map_ne_zero_iff _ (algebraMap L₀ S).injective).mpr (seed_adapted s.pointRoot h).direction
  obtain ⟨det,comp⟩ := e
  obtain ⟨A,g,δ,aa,gg,basis⟩ := normalize_frame z ha det n
  apply (frame_iff s p q c F E b l).mp
  refine ⟨A,g,δ,aa,gg,fun x => ?_⟩
  obtain ⟨y,w,u⟩ := comp x
  rw [basis] at u
  exact (suffix_iff s p q c l).mp ⟨y,w,u⟩

end
end EPI.Elliptic.Binary
