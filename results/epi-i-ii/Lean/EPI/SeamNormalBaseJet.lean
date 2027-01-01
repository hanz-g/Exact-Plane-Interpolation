import EPI.SeamNormalBaseTangents

/-! Dividing by one exceptional factor restricts exactly to the affine tangent functional. -/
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

theorem radial (p : K × K) (i : Fin 2) (t : z 0 = 0) :
    source p i z = markCoordinate p ∧
    PlaneBlowup.push i z ![1,0] = PlaneBlowup.ray i (z 1) := by
  constructor <;> funext k <;> simp [source,PlaneBlowup.push,t]

theorem linear_value (i : Fin 2) (g : f ∈ markedIdeal p ^ 1) (h : z 0 = 0) :
    eval z (strict p i 1 f) = Image.diff (markCoordinate p) f (PlaneBlowup.ray i (z 1)) := by
  have r := PlaneBlowup.chain p i z ![1,0] f
  rw [strict_factor i g,pow_one,diff_mul,eval_X,h,zero_mul,zero_add,diff_x,
    (radial p i h).1,(radial p i h).2] at r
  simpa using r

theorem projected_up (p : K × K) (B : Fin 3 → K) :
    up K (projected p B) = B - B 0 • planePoint p := by
  funext k
  fin_cases k <;> simp [up,projected,planePoint,show markCoordinate p 0 = p.1 from rfl,
    show markCoordinate p 1 = p.2 from rfl,mul_comm]

theorem affine_linear {d : ℕ} (g : F.IsHomogeneous d) (t : eval (planePoint p) F = 0)
    (B : Fin 3 → K) :
    Image.diff (markCoordinate p) (Coble.affine F) (projected p B) =
      Image.diff (planePoint p) F B := by
  rw [affine_diff,projected_up,map_sub,map_smul,diff_euler g,t,mul_zero,smul_zero,sub_zero]

theorem affine_scale {d : ℕ} (g : F.IsHomogeneous d) (t : eval (planePoint p) F = 0)
    (B : Fin 3 → K) (a : K) :
    Image.diff (a • planePoint p) F B =
      a^(d-1)*Image.diff (markCoordinate p) (Coble.affine F) (projected p B) := by
  rw [diff_scale _ _ _ g,affine_linear g t]
end
end EPI.Incidence.Coble.NormalBase
