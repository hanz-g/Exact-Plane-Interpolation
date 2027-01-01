import EPI.SeamNormalBaseOnto

/-! Coordinate tests for a plane chart and an angular chart. -/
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

theorem vector_axis (r : Patch) (z : Fin 2 → K) :
    vector z r (PlaneOverlap.axis r) = 1 := by cases r <;> rfl

theorem vector_free (r : Patch) (z : Fin 2 → K) (i : Fin 2) :
    vector z r (free r i) = z i := by cases r <;> fin_cases i <;> rfl

theorem vector_parallel (h : P ≠ 0) :
    Parallel (vector z r) P ↔ P (PlaneOverlap.axis r) ≠ 0 ∧
      ∀ k, P (free r k) = P (PlaneOverlap.axis r) * z k := by
  have t : Parallel (vector z r) P ↔ P = P (PlaneOverlap.axis r) • vector z r := by
    refine ⟨fun d => ?_,fun w => (Parallel.of_scale w).symm⟩
    obtain ⟨c,w⟩ := d.symm.scale (CenterMeet.chart_not_zero r z)
    rw [w,Pi.smul_apply,smul_eq_mul,vector_axis,mul_one]
  rw [t]
  constructor
  · intro b
    refine ⟨fun m => h (b.trans (by rw [m,zero_smul])),fun k => ?_⟩
    exact (congrFun b (free r k)).trans (by rw [Pi.smul_apply,smul_eq_mul,vector_free])
  rintro ⟨_,f⟩
  funext k
  rcases PlaneOverlap.exhaustive r k with w|⟨l,rfl⟩
  · rw [w,Pi.smul_apply,smul_eq_mul,vector_axis,mul_one]
  rw [Pi.smul_apply,smul_eq_mul,vector_free,f]

theorem ray_parallel (h : u ≠ 0) :
    Parallel (PlaneBlowup.ray i a) u ↔ u i ≠ 0 ∧ u i.rev = u i * a := by
  constructor
  · intro m
    have w := m i i.rev
    rw [ray_eq,ray_rev,one_mul,mul_comm] at w
    refine ⟨fun k => h ?_,w⟩
    obtain ⟨t,g⟩ := m.symm.scale (ray_ne i a)
    rw [g,Pi.smul_apply,smul_eq_mul,ray_eq,mul_one] at k
    rw [g,k,zero_smul]
  rintro ⟨_,t⟩
  apply Parallel.symm
  apply Parallel.of_scale (c:=u i)
  funext k
  have d : ∀ k i : Fin 2, k = i ∨ k = i.rev := by decide
  rcases d k i with rfl|rfl
  · rw [Pi.smul_apply,smul_eq_mul,ray_eq,mul_one]
  rw [Pi.smul_apply,smul_eq_mul,ray_rev,t]
end
end EPI.Incidence.Coble.NormalBase
