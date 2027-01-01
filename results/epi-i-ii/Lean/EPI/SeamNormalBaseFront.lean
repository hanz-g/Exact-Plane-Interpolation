import EPI.SeamNormalBaseFormula

/-! The two blowup relations reduce to a radius and a ratio, including when the radius is zero. -/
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

theorem front_free (k : Fin 2) : free .front k = k.succ := by fin_cases k <;> rfl

theorem front_iff (p : K × K) (i : Fin 2) (h : P ≠ 0) :
    Parallel (vector (source p i z) .front) P ↔ P 0 ≠ 0 ∧
      ∀ k, projected p P k = P 0 * z 0 * PlaneBlowup.ray i (z 1) k := by
  rw [vector_parallel h]
  simp only [PlaneOverlap.axis,front_free,projected,source]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  constructor <;> intro t <;> linear_combination t

theorem angular_iff [CharZero K] (e : FieldOfDefinition →+* K) (j : Ten) (i : Fin 2)
    (h : u ≠ 0) (z : Fin 2 → K) :
    Match e u (.over j i) z ↔
      Image.atPair (point e) u 0 ≠ 0 ∧ angular e j u i ≠ 0 ∧
      eval u (pair (point e) j) * angular e j u i = Image.atPair (point e) u 0 * z 0 ∧
      angular e j u i.rev = angular e j u i * z 1 := by
  rw [Match,front_iff _ _ (atPair_ne (opens e) (point_solves e) h),ray_parallel (angular_free e j h)]
  simp only [displacement]
  constructor
  · rintro ⟨⟨a,t⟩,b,g⟩
    exact ⟨a,b,by simpa only [ray_eq,mul_one] using t i,g⟩
  rintro ⟨a,b,d,g⟩
  refine ⟨⟨a,fun k => ?_⟩,b,g⟩
  have l : ∀ k i : Fin 2, k = i ∨ k = i.rev := by decide
  rcases l k i with rfl|rfl
  · rw [ray_eq,mul_one,d]
  rw [ray_rev,g,← mul_assoc,d]
end
end EPI.Incidence.Coble.NormalBase
