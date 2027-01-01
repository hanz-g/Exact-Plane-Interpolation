import EPI.SeamNormalBaseFront

/-! Uniform explicit rational formula and uniqueness of the point on a chosen chart. -/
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

theorem eval_direction (e : FieldOfDefinition →+* K) (j : Ten) (u : Fin 2 → K) (i : Fin 2) :
    eval u (NormalBase.numerator e j i) = angular e j u i := rfl

theorem fractions [CharZero K] (e : FieldOfDefinition →+* K) (s : PatchIndex)
    (h : u ≠ 0) (z : Fin 2 → K) :
    Match e u s z ↔ eval u (denominator e s) ≠ 0 ∧
      ∀ k, eval u (components e s k) = eval u (denominator e s) * z k := by
  cases s with
  | plain r =>
    simp only [Match,vector_parallel (atPair_ne (opens e) (point_solves e) h),
      components,denominator,eval_V]
  | over j i =>
    rw [angular_iff _ _ _ h]
    simp only [denominator,components,Fin.forall_fin_two,cons_val_zero,cons_val_one,
      map_mul,map_pow,eval_V,eval_direction]
    constructor
    · rintro ⟨a,b,d,g⟩
      refine ⟨mul_ne_zero a b,?_,?_⟩
      · linear_combination (angular e j u i) * d
      rw [g,mul_assoc]
    rintro ⟨t,d,g⟩
    have a := left_ne_zero_of_mul t
    have b := right_ne_zero_of_mul t
    refine ⟨a,b,mul_left_cancel₀ b ?_,mul_left_cancel₀ a ?_⟩
    · linear_combination d
    rw [g,mul_assoc]

theorem match_unique [CharZero K] (e : FieldOfDefinition →+* K) (s : PatchIndex)
    (g : u ≠ 0) (p : Match e u s z) (q : Match e u s w) : z = w := by
  obtain ⟨d,f⟩ := (fractions e s g z).mp p
  exact funext fun k => mul_left_cancel₀ d ((f k).symm.trans (((fractions e s g w).mp q).2 k))
end
end EPI.Incidence.Coble.NormalBase
