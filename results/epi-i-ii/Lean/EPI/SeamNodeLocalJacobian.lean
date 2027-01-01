import EPI.SeamNodeLocalSecant

/-! Two independent special differentials make every matrix of divided differences a unit matrix in the sense of invertibility. -/
namespace EPI.Incidence.Coble.NodeLocal
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {D E D' E' : Fin 2 → A}

def detRows {R : Type*} [CommRing R] (D E : Fin 2 → R) := D 0 * E 1 - D 1 * E 0

def Independent (z : Fin 2 → K) (f g : Bin K) :=
  detRows (rowAt z f) (rowAt z g) ≠ 0

theorem independent_iff : Independent z f g ↔ ¬ FastSmooth.Tangent z f g := by
  simp only [Independent,detRows,rowAt,ne_eq,sub_eq_zero]
  constructor
  · exact fun h k => h (by rw [mul_comm,mul_comm _ (eval z (pderiv 0 g)),k 1 0])
  intro h k
  apply h
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact (mul_comm ..).trans (k.symm.trans (mul_comm ..))
  · exact (mul_comm ..).trans (k.trans (mul_comm ..))
  · rfl

theorem det_unit (l : Thick ρ al) (t : Independent z (MvPolynomial.map ρ F) (MvPolynomial.map ρ G))
    (b : secant ρ z x y F D) (c : secant ρ z x y G E) : IsUnit (detRows D E) := by
  apply l.unit
  rw [detRows,map_sub,map_mul,map_mul,b.1,b.1,c.1,c.1]
  exact t

theorem coordinates_eq (l : Thick ρ al)
    (t : Independent z (MvPolynomial.map ρ F) (MvPolynomial.map ρ G))
    (p : ρ ∘ x = z) (q : ρ ∘ y = z)
    (u : eval y F = eval x F) (v : eval y G = eval x G) : y = x := by
  obtain ⟨D,b⟩ := divided p q F
  obtain ⟨E,c⟩ := divided p q G
  obtain ⟨s,r⟩ := isUnit_iff_exists_inv.mp (det_unit l t b c)
  have m := b.2
  have n := c.2
  rw [u,sub_self] at m
  rw [v,sub_self] at n
  unfold detRows at r
  funext i
  apply sub_eq_zero.mp
  fin_cases i
  · change y 0 - x 0 = 0
    linear_combination -s * E 1 * m + s * D 1 * n - (y 0-x 0)*r
  · change y 1 - x 1 = 0
    linear_combination s * E 0 * m - s * D 0 * n - (y 1-x 1)*r

end
end EPI.Incidence.Coble.NodeLocal
