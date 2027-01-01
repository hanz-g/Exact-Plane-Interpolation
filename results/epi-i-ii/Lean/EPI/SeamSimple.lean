import EPI.SeamJetCriterion

/-! Every central solution automatically satisfies the simple-point condition in every layer. The constant term of the initial line is therefore forced. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

variable {G : Fin (m+1) → R K}

theorem slide_zero (P : Bin A) : slide 0 P = P := by
  have t : slide (0:A) = RingHom.id _ := by
    ext i
    · simp [slide,plug]
    fin_cases i <;> simp [slide,plug]
  rw [t];rfl

theorem translated_zero (w : Fin (m+1) → A) : translated 0 w = w := by
  funext i
  rw [translated,slide_zero,coeff_poly]

theorem Jets.simple (z : Jets j f W G) (t : j ∈ markedIdeal (0,0) ^ 2)
    (u : f ∈ markedIdeal (0,0) ^ 1) (i : Fin (m+1)) : W i ∈ markedIdeal (0,0) ^ 1 := by
  have l : translated f W i - j * G i ∈ markedIdeal (0,0) ^ 1 :=
    Ideal.pow_le_pow_right (by omega) (z i).remainder
  have a := mem_one.mp (Ideal.pow_le_pow_right (by decide : 1 ≤ 2) t)
  rw [mem_one,map_sub,map_mul,a,zero_mul,sub_zero] at l
  have y := congrFun (translated_map (eval (markCoordinate ((0,0) : K × K))) f W) i
  rw [mem_one.mp u,translated_zero,Function.comp_apply,Function.comp_apply] at y
  exact mem_one.mpr (y.symm.trans l)

theorem Jets.constant (z : Jets j f W G) (t : j ∈ markedIdeal (0,0) ^ 2)
    (u : f ∈ markedIdeal (0,0) ^ 1) {c : K} (l : W 0 = X 0 + C c) : c = 0 := by
  have b := mem_one.mp (z.simple t u 0)
  rw [l,map_add,eval_X,eval_C] at b
  exact (zero_add _).symm.trans b

theorem add_point (a : f ∈ sections (site x) (layer n 0)) (t : f ∈ markedIdeal (0,0) ^ 1) :
    f ∈ sections (site x) (layer n 1) := by
  refine mem_sections.mpr ⟨(mem_sections.mp a).1,fun i => ?_⟩
  by_cases k : i = 0
  · subst i
    rw [first_site];exact t
  simpa only [layer,systemClass,ordersOf,ite_eq_right k] using (mem_sections.mp a).2 i

end
end EPI.Incidence.Coble.Seam
