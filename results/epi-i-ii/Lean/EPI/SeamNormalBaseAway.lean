import EPI.SeamNormalBaseEvaluation

/-! Away from the exceptional line, the rows differ from ordinary ones by the radial factor. -/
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

theorem front_point (p : K × K) (i : Fin 2) (z : Fin 2 → K) :
    planePoint ((source p i z) 0,(source p i z) 1) = vector (source p i z) .front := rfl

theorem eval_aff (u : Fin 2 → K) (F : H 3 K) :
    eval u (Coble.affine F) = eval (vector u .front) F := by
  rw [← PlaneOverlap.front,CenterMeet.dehom_value]

theorem moved_values (Q : Quartics (point e)) (j : Ten) (i : Fin 2) (z : Fin 2 → K) (l k : Fin 2) :
    eval (vector (source (site (point e) j) i z) .front) (Q.forms l k) =
      z 0 * values (radialQ Q j i) z l k := by
  rw [← eval_aff,strict_value i z (through_site Q j l k),pow_one]
  rfl

theorem away_read [CharZero K] (Q : Quartics (point e)) (h : u ≠ 0) (w : z 0 ≠ 0)
    (g : ¬ OnMark (point e) (vector (source (site (point e) j) i z) .front))
    (t : Parallel (vector (source (site (point e) j) i z) .front) (Image.atPair (point e) u)) :
    Encodes (values (radialQ Q j i) z) u := by
  obtain ⟨d,c,n,f⟩ := ordinary_values Q h g (CenterMeet.chart_not_zero _ _) t
  refine ⟨d,c/z 0,div_ne_zero n w,fun l k => ?_⟩
  apply mul_left_cancel₀ w
  dsimp only at f
  rw [← moved_values,f]
  field_simp
end
end EPI.Incidence.Coble.NormalBase
