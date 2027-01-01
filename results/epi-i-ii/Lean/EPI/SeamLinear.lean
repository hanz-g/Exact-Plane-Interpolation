import EPI.SeamRecover

/-! Linearity of extraction of the translated coefficients, including compatibility with an arbitrary rescaling in the ground field. -/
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

variable {Y Z : Fin (m+1) → A}

theorem polynomial_add (Y Z : Fin (m+1) → A) :
    polynomial (Y+Z) = polynomial Y + polynomial Z := by
  simp [polynomial,Finset.sum_add_distrib]

theorem polynomial_left (a : A) (Y : Fin (m+1) → A) :
    polynomial (fun i => a * Y i) = C a * polynomial Y := by
  simp [polynomial,binary_monomial,mul_sum,mul_assoc]

theorem translated_add (a : A) (Y Z : Fin (m+1) → A) :
    translated a (Y+Z) = translated a Y + translated a Z := by
  funext i
  simp only [translated,polynomial_add,map_add,Pi.add_apply,AddMonoidAlgebra.coeff_add]
  rfl

theorem translated_left (a b : A) (Y : Fin (m+1) → A) :
    translated b (fun i => a * Y i) = fun i => a * translated b Y i := by
  have e : slide b (C a) = C a := by simp [slide,plug]
  funext i
  rw [translated,polynomial_left,map_mul,e,coeff_C_mul,translated]

theorem translated_sub (a : A) (Y Z : Fin (m+1) → A) :
    translated a (Y-Z) = translated a Y - translated a Z := by
  rw [eq_sub_iff_add_eq,← translated_add,sub_add_cancel]

theorem profile_add (x : Point K) (f : R K) (W R' : Fin (m+1) → R K) :
    profile x f (W+R') = profile x f W + profile x f R' := by
  rw [profile,profile,profile,← translated_add]
  congr 1
  funext i
  simp [mul_add,add_mul]

theorem profile_smul (x : Point K) (f : R K) (a : K) (W : Fin (m+1) → R K) (i) :
    profile x f (a • W) i = scalar K a * profile x f W i := by
  let Y : Fin (m+1) → Rat K := fun i => common x * inc (W i) * ratio x ^ i.val
  have b : (fun i : Fin (m+1) => common x * inc ((a • W) i) * ratio x ^ i.val) =
      fun i => scalar K a * Y i := by
    funext i
    simp only [Pi.smul_apply,smul_eq_C_mul,map_mul,scalar,RingHom.comp_apply,Y]
    ring
  rw [profile,b,translated_left]
  rfl

theorem profile_sub (x : Point K) (f : R K) (W R' : Fin (m+1) → R K) :
    profile x f (W-R') = profile x f W - profile x f R' := by
  rw [eq_sub_iff_add_eq,← profile_add,sub_add_cancel]

end
end EPI.Incidence.Coble.Seam
