import EPI.SeamNormalBaseEnd

/-! Both directions of the parametrization criterion for every chart, including exceptional points. -/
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

variable [CharZero K] [IsAlgClosed K]

theorem onto (l : Equation (point e) F) (h : eval z (curve e F s) = 0) :
    ∃ u, u ≠ 0 ∧ Match e u s z := by
  obtain ⟨u,g,d⟩ := l.surjective (opens e) (point_solves e) (proj_zero l h)
  cases s with
  | plain r => exact ⟨u,g,d⟩
  | over j i =>
    by_cases k : z 0 = 0
    · obtain ⟨b,t,_⟩ := (exceptional l j k i).mp h
      exact ⟨_,param_ne (point e) j b,(end_match e k j i b).mpr t⟩
    exact ⟨u,g,d,angle g k d⟩

theorem Match.on_curve (l : Equation (point e) F) (g : u ≠ 0) (m : Match e u s z) :
    eval z (curve e F s) = 0 := by
  obtain ⟨a,w⟩ := m.plane.scale (atPair_ne (opens e) (point_solves e) g)
  have d : eval (proj e s z) F = 0 := by
    rw [w,l.degree.eval_smul,← pull_at,l.vanishes,map_zero,mul_zero]
  cases s with
  | plain r => rw [curve,CenterMeet.dehom_value];exact d
  | over j i =>
    by_cases t : z 0 = 0
    · obtain ⟨b,_,_,_,v⟩ := at_end g t m
      exact v.cone ((affine_sextic e l).1.order j).1 (on_cone l j b)
    have k : Coble.affine F ∈ markedIdeal (site (point e) j) ^ 2 :=
      ((affine_sextic e l).1.order j).1
    rw [proj,← eval_aff,strict_value i z k] at d
    exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero _ t)
end
end EPI.Incidence.Coble.NormalBase
