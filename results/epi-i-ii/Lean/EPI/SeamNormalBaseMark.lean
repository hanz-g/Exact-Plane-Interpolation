import EPI.SeamNormalBaseJet

/-! The two pairs vanish at every site and have a common nonzero linear multiplier along each branch. -/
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

theorem vanish_site (Q : Quartics (point e)) (j : Ten) (i k : Fin 2) :
    eval (planePoint (site (point e) j)) (Q.forms i k) = 0 := by
  have g := Q.mark i k (ordered j)
  have t := Coble.homogeneous e j
  change Image.mark (point e) (ordered j) = _ • planePoint (site (point e) j) at t
  rw [t,((Q.inv i).type k).eval_smul] at g
  exact (mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (Coble.chart e j))

theorem through_site (Q : Quartics (point e)) (j : Ten) (i k : Fin 2) :
    Coble.affine (Q.forms i k) ∈ markedIdeal (site (point e) j) ^ 1 := by
  rw [mem_one,affine_value,vanish_site]

theorem branch_linear [CharZero K] (Q : Quartics (point e)) (j : Ten) (b : Bool) :
    ∃ c : K, c ≠ 0 ∧ ∀ i k,
      Image.diff (markCoordinate (site (point e) j)) (Coble.affine (Q.forms i k))
        (tangent (point e) j b) = c * param (point e) j b i ^ 3 * param (point e) j b k := by
  obtain ⟨a,g,h⟩ := source_scale e j b
  let n := (ordered j,b)
  let t := Image.diff (branch (point e) n) (conductor (point e)) (Image.run n)
  refine ⟨t/a^3,div_ne_zero (conductor_simple (opens e) n) (pow_ne_zero _ g),fun i k => ?_⟩
  have f := Q.linear i k n
  change Image.diff (Image.atPair (point e) (param (point e) j b)) _ _ =
    t * param (point e) j b i ^ 3 * param (point e) j b k at f
  rw [h,affine_scale ((Q.inv i).type k) (vanish_site Q j i k)] at f
  apply mul_left_cancel₀ (pow_ne_zero 3 g)
  rw [show a^3 * (t / a^3 * param (point e) j b i ^ 3 * param (point e) j b k) =
      t * param (point e) j b i ^ 3 * param (point e) j b k by field_simp]
  exact f
end
end EPI.Incidence.Coble.NormalBase
