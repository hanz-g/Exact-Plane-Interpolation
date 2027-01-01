import EPIEllipticBinaryShiftConvolution

/-! The two primitive theta series have even and odd support respectively, with a quadratic coefficient bound. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}


def atom (K : Type*) [Field K] (t : ℕ) (a d : ℤ) : PowerSeries K :=
  if Even (d-a) then X ^ (t*d.natAbs^2) else 0

theorem atom_even (t : ℕ) (a d : ℤ) : atom K t a (-d) = atom K t a d := by
  simp only [atom,Int.natAbs_neg]
  simp only [show Even (-d-a) ↔ Even (d-a) from by simp only [Int.even_iff]; omega]

theorem atom_parity (t : ℕ) (a : ℤ) : Parity a (atom K t a) :=
  fun _ e => ite_eq_right e

theorem atom_decay (q : 0 < t) (a : ℤ) : Decay (atom K t a) := by
  intro r
  apply (Set.finite_Icc (-(r:ℤ)) (r:ℤ)).subset
  intro d u
  have l : d.natAbs < r := by
    by_contra! e
    apply u
    rw [atom]
    split
    · apply pow_dvd_pow
      exact e.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ q))
    exact dvd_zero _
  rw [Set.mem_Icc]
  omega

end
end EPI.Elliptic.Binary
