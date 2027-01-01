import EPI.SeamNormalBaseCharts

/-! The angular relation is automatic away from the exceptional line. -/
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

theorem project_source (p : K × K) (i : Fin 2) (z : Fin 2 → K) :
    projected p (vector (source p i z) .front) = z 0 • PlaneBlowup.ray i (z 1) := by
  funext k
  fin_cases k <;> simp [projected,vector,source]

theorem project_scale (p : K × K) (a : K) (P : Fin 3 → K) :
    projected p (a • P) = a • projected p P := by
  funext k
  simp only [projected,Pi.smul_apply,smul_eq_mul]
  ring

theorem project_param (e : FieldOfDefinition →+* K) (j : Ten) (u : Fin 2 → K) :
    projected (site (point e) j) (Image.atPair (point e) u) =
      eval u (pair (point e) j) • angular e j u := funext (displacement e j u)

theorem angle [CharZero K] (h : u ≠ 0) (v : z 0 ≠ 0)
    (m : Parallel (vector (source (site (point e) j) i z) .front) (Image.atPair (point e) u)) :
    Parallel (PlaneBlowup.ray i (z 1)) (angular e j u) := by
  obtain ⟨a,r⟩ := m.scale (atPair_ne (opens e) (point_solves e) h)
  have t := project_source (site (point e) j) i z
  rw [r,project_scale,project_param,smul_smul] at t
  apply Parallel.of_scale (c:=(z 0)⁻¹ * (a * eval u (pair (point e) j)))
  rw [mul_smul,t,inv_smul_smul₀ v]
end
end EPI.Incidence.Coble.NormalBase
