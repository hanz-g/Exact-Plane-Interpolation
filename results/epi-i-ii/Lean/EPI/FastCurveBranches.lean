import EPI.FastCurveDenominator
import EPI.FastCurveCut

/-! The loss product restores a uniform order at each of the eighteen finite branches. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {S : Finset (Fin 9)} {δ : ℕ}
variable {i : Fin 9} {z : Pairs}
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

variable {k : ℕ} {H₀ : H 3 K}

theorem node_branch [CharZero K] (e : FieldOfDefinition →+* K)
    (z : Pairs) (y : atNode (point e) j = 0)
    (h : F.IsHomogeneous d) (p : affine F = f)
    (l : ∃ b, f + j*b ∈ markedIdeal (site (point e) (indexOf z.1)) ^ n) :
    Cusp.linear (point e) z ^ n ∣ pull (point e) F := by
  obtain ⟨b,l⟩ := l
  obtain ⟨G,r,v⟩ := lift_form (le_refl (f+j*b).totalDegree)
  apply change_degree e z h r
  · rw [p,v,map_add,map_mul,y,zero_mul,add_zero]
  apply branch_order r (v.symm ▸ l : affine G ∈ markedIdeal _ ^ n)
  intro i
  have t := origin_divides e (indexOf z.1) z.2 i
  rw [ordered_index] at t
  exact t

theorem complete_order (h : Shape a (k+m) δ S) (z : Pairs) (i : Fin (m+1))
    (v : Cusp.linear x z ^ (ordersOf a (indexOf z.1) - 2*i.rev.val) ∣ p) :
    Cusp.linear x z ^ (2*(k+i.val)) ∣ cut x S * p := by
  have t := h.other z.1
  have r := BiranII.rev_total i
  unfold ordersOf at v
  by_cases b : z.1 ∈ S
  · rw [ite_eq_left b] at t
    have q := mul_dvd_mul (cut_divides x b z.2) v
    rw [← pow_succ'] at q
    exact (pow_dvd_pow _ (by omega)).trans q
  rw [ite_eq_right b] at t
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans v) _

theorem restore_finite [CharZero K] (e : FieldOfDefinition →+* K)
    (y : atNode (point e) j = 0) (h : Shape a (k+m) δ S)
    (i : Fin (m+1)) (u : F.IsHomogeneous d) (r : affine F = f)
    (l : ∀ t, t ≠ 0 → ∃ b, f + j*b ∈ markedIdeal (site (point e) t) ^ (ordersOf a t - 2*i.rev.val)) :
    (Cusp.finite (point e)) ^ (2*(k+i.val)) ∣ cut (point e) S * pull (point e) F := by
  rw [← product_linear]
  apply collect (opens e)
  intro z
  exact complete_order h z i (node_branch e z y u r (l _ (index_ne _)))

end
end EPI.Incidence.Coble.FastCurve
