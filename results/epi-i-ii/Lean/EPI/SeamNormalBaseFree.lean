import EPI.SeamNormalBaseBranch

/-! No base point remains for any of the ten angular maps. -/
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

theorem projected_zero (p : K × K) (P : Fin 3 → K) :
    projected p P = 0 ↔ P = P 0 • planePoint p := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    rw [← projected_up,h,map_zero]
  intro h
  have t := projected_up p P
  rw [sub_eq_zero.mpr h] at t
  funext i
  fin_cases i
  · exact congrFun t 1
  exact congrFun t 2

theorem branch_fiber [CharZero K] (e : FieldOfDefinition →+* K) (j : Ten) (g : u ≠ 0)
    (h : projected (site (point e) j) (Image.atPair (point e) u) = 0) :
    ∃ b c, c ≠ (0:K) ∧ u = c • param (point e) j b := by
  have t := Parallel.of_scale ((projected_zero _ _).mp h)
  have l : planePoint (site (point e) j) ≠ 0 := fun r => one_ne_zero (congrFun r 0)
  obtain ⟨b,q⟩ := (mark_fiber (opens e) (point_solves e) g (ordered j)).mp
    (t.trans l (mark_at e j))
  obtain ⟨c,r⟩ := q.scale (param_ne _ j b)
  exact ⟨b,c,fun z => g (by rw [r,z,zero_smul]),r⟩

theorem angular_free [CharZero K] (e : FieldOfDefinition →+* K) (j : Ten) (g : u ≠ 0) :
    angular e j u ≠ 0 := by
  intro h
  obtain ⟨b,c,d,w⟩ := branch_fiber e j g (by
    funext k
    rw [displacement,h,Pi.zero_apply,mul_zero])
  rw [w,angular_scale] at h
  exact smul_ne_zero (pow_ne_zero _ d) (angular_branch e j b) h

theorem pair_fiber [CharZero K] (e : FieldOfDefinition →+* K) (j : Ten) (g : u ≠ 0) :
    eval u (pair (point e) j) = 0 ↔
      projected (site (point e) j) (Image.atPair (point e) u) = 0 := by
  constructor
  · intro t
    funext k
    rw [displacement,t,zero_mul,Pi.zero_apply]
  intro h
  obtain ⟨b,c,_,r⟩ := branch_fiber e j g h
  rw [r,(pair_deg _ _).eval_smul,pair_zero,mul_zero]
end
end EPI.Incidence.Coble.NormalBase
