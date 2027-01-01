import EPI.SeamNormalBaseFractions

/-! Two diagonal sections cover the allowed center, with the inverse given by the opposite entry. -/
namespace EPI.Incidence.Coble.NormalBase
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.PlaneBlowup
variable {K : Type*} [Field K] {e : FieldOfDefinition →+* K} {x : Point K}
variable {i k l : Fin 2} {u v z w : Fin 2 → K} {P B : Fin 3 → K}
variable {j : Ten} {n : Node} {b : Bool} {F : H 3 K} {p : K × K}
variable {f : H 2 K} {q : Fin 2 → H 3 K} {a c : K}

variable {Q : Quartics (point e)}
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastContacts
variable {r : Patch}
variable {s : PatchIndex}

def diagonal (Q : Quartics (point e)) (s : PatchIndex) (i : Fin 2) := rows Q s i i
def opposite (Q : Quartics (point e)) (s : PatchIndex) (i : Fin 2) := rows Q s i i.rev

theorem row_ratio (g : Encodes (values (rows Q s) z) u) (i : Fin 2)
    (w : eval z (diagonal Q s i) ≠ 0) (p : eval z (diagonal Q s i)*a = eval z (opposite Q s i)) :
    u = u i • PlaneBlowup.ray i a := by
  have k := g.read i i.rev
  change eval z (opposite Q s i) * u i = eval z (diagonal Q s i) * u i.rev at k
  have t : u i.rev = u i*a := by
    apply mul_left_cancel₀ w
    rw [← k,← p]
    ring
  funext r
  have b : ∀ r i : Fin 2, r = i ∨ r = i.rev := by decide
  rcases b r i with rfl|rfl
  · rw [Pi.smul_apply,smul_eq_mul,ray_eq,mul_one]
  rw [Pi.smul_apply,smul_eq_mul,ray_rev,t]

theorem two_opens [CharZero K] [IsAlgClosed K] (Q : Quartics (point e))
    (l : Equation (point e) F) (h : ¬ avoid e s z) (w : eval z (curve e F s) = 0) :
    ∃ i, eval z (diagonal Q s i) ≠ 0 := by
  obtain ⟨u,g,b⟩ := onto l w
  exact (match_read Q g h b).opens

theorem inverse_point [CharZero K] [IsAlgClosed K] (l : Equation (point e) F)
    (h : ¬ avoid e s z) (w : eval z (curve e F s) = 0)
    (v : eval z (diagonal Q s i) ≠ 0) (p : eval z (diagonal Q s i)*a = eval z (opposite Q s i)) :
    Match e (PlaneBlowup.ray i a) s z := by
  obtain ⟨u,g,b⟩ := onto l w
  have r := match_read Q g h b
  have t := (r.diag i).mp v
  have m := b.scale (u i)⁻¹
  conv at m => arg 2; arg 2; rw [row_ratio r i v p]
  rw [inv_smul_smul₀ t] at m
  exact m
end
end EPI.Incidence.Coble.NormalBase
