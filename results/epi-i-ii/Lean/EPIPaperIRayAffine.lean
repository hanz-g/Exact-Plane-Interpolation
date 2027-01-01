import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A normalized affine chart for Paper I, Proposition 4.4. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Pencil (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  J : V →L[ℝ] V →L[ℝ] ℝ
  sym : ∀ u v, J u v = J v u
  K : V
  Z : V
  L : V
  unit : J K Z = 1
  perp : J K L = 0
  canonical : J K K = -1

namespace Pencil
variable (F : Pencil V)

def sq (x : V) : ℝ := F.J x x

def line (a : ℝ) := F.Z + a • F.L

def project (p : V × ℝ) := p.1 + F.line p.2

def target : Set V := {x | F.J F.K x = 1 ∧ F.sq x = 0}

def source : Set (V × ℝ) := {p | F.J F.K p.1 = 0 ∧ F.sq p.1 = 0 ∧ F.sq (F.project p) = 0}

theorem k_line (a : ℝ) : F.J F.K (F.line a) = 1 := by
  simp [line,F.unit,F.perp]

theorem maps {p : V × ℝ} (h : p ∈ F.source) : F.project p ∈ F.target := by
  refine ⟨?_,h.2.2⟩
  rw [project,map_add,h.1,k_line,zero_add]

theorem line_step (a t : ℝ) : F.line (a+t) = F.line a + t • F.L := by
  rw [line,add_smul,← add_assoc]
  rfl

theorem add_left (u v w : V) : F.J (u+v) w = F.J u w + F.J v w := by
  rw [F.sym (u+v),map_add,F.sym w u,F.sym w v]

theorem scale_left (u v : V) (t : ℝ) : F.J (t • u) v = t * F.J u v := by
  rw [F.sym (t • u),map_smul,F.sym v u,smul_eq_mul]

theorem sq_add (u v : V) : F.sq (u+v) = F.sq u + 2 * F.J u v + F.sq v := by
  unfold sq
  rw [map_add,F.sym (u+v) u,F.sym (u+v) v,map_add,map_add,F.sym v u]
  ring

theorem sq_scale (a : ℝ) (u : V) : F.sq (a • u) = a^2 * F.sq u := by
  unfold sq
  rw [map_smul,F.sym (a • u) u,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem sq_step (u v : V) (t : ℝ) :
    F.sq (u + t • v) = F.sq u + 2*t*F.J u v + t^2 * F.sq v := by
  rw [F.sq_add,F.sq_scale,map_smul,smul_eq_mul]
  ring

theorem smooth_project : ContDiff ℝ ∞ F.project :=
  contDiff_fst.add (contDiff_const.add (contDiff_snd.smul contDiff_const))

theorem smooth_sq : ContDiff ℝ ∞ F.sq :=
  F.J.contDiff.clm_apply contDiff_id

end Pencil

end
end EPI.RayPair
