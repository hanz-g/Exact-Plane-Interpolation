import EPIEllipticDegreeWindow

/-! Normalize at the chosen representative. Only integral powers of the period unit are needed. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {t : ℕ} {k : ℕ}

open PowerSeries
variable {L : (PowerSeries K)ˣ} {ξ : PowerSeries K}

def atom (h v : ℤ) (j k : ℕ) (L : (PowerSeries K)ˣ) (ξ : PowerSeries K)
    (u : ℤ) (e : ℕ) : PowerSeries K :=
  ↑(L ^ ((u-v)/h)) * (jet ξ e j * (u:PowerSeries K)^k)

def term (n : ℕ) (h N : ℤ) (l : ℕ → ℤ) (v : ℤ) (d j k : ℕ)
    (L : (PowerSeries K)ˣ) (ξ : PowerSeries K) (y : ℤ × ℕ) : PowerSeries K :=
  if Orbit n h v d y.1 y.2 ∧ j ≤ y.2 then
    atom h v j k L ξ y.1 y.2 * X ^ delay n h N l v d j y else 0

theorem coefficient_finite (b : Balanced n h l) (m : 0 < n)
    (N v : ℤ) (d j k t : ℕ) (L : (PowerSeries K)ˣ) (ξ : PowerSeries K) :
    Function.HasFiniteSupport (fun y => coeff t (term n h N l v d j k L ξ y)) := by
  apply (window_finite b m N j (t+energy n h N l v d d)).subset
  refine Function.support_subset_iff.mpr fun y a => ?_
  dsimp only [term] at a
  split at a
  · rw [coeff_mul_X_pow'] at a
    split at a
    · rename_i s
      change energy n h N l y.1 y.2 j ≤ _
      unfold delay at s
      omega
    contradiction
  simp at a

theorem coeff_inverse (L : (PowerSeries K)ˣ) :
    constantCoeff (↑(L⁻¹) : PowerSeries K) = (constantCoeff L.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul,Units.inv_mul,map_one]

theorem atom_here (h v : ℤ) (j k e : ℕ) (L : (PowerSeries K)ˣ) (ξ : PowerSeries K) :
    constantCoeff (atom h v j k L ξ v e) =
      jet (constantCoeff ξ) e j * (v:K)^k := by
  simp [atom,jet_map]

theorem atom_other (a : 0 < h) (v : ℤ) (j k e : ℕ) (L : (PowerSeries K)ˣ)
    (ξ : PowerSeries K) :
    constantCoeff (atom h v j k L ξ (v-h) e) = (constantCoeff L.val)⁻¹ *
      (jet (constantCoeff ξ) e j * ((v-h:ℤ):K)^k) := by
  have p : (v-h-v)/h = -1 := by
    rw [show v-h-v = -h by omega,Int.neg_ediv_of_dvd (dvd_refl _),Int.ediv_self a.ne']
  rw [atom,p,zpow_neg_one,map_mul,coeff_inverse,map_mul,jet_map,map_pow,map_intCast]

end
end EPI.Elliptic
