import EPI.SeamTranslate

/-! Transport all plane representatives to a common denominator and translate the first binary coordinate. -/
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

def profile (x : Point K) (f : R K) (r : Fin (m+1) → R K) : Fin (m+1) → Rat K :=
  translated (atNode x f) (fun i => common x * inc (r i) * ratio x ^ i.val)

theorem profile_planar (t : ∀ i, Planar x i.val (W i) (R' i)) (f : R K) :
    profile x f R' = atNode x ∘ translated f W := by
  rw [translated_map,profile]
  congr 1
  exact funext fun i => (t i).normalize.symm

theorem profile_value (x : Point K) (R' : Fin (m+1) → R K) (a b : Rat K) (f : R K) :
    Bridge.atPair a b (polynomial (profile x f R')) =
      common x * Bridge.atPair (a+atNode x f*b) (ratio x*b) (MvPolynomial.map inc (polynomial R')) := by
  rw [profile,translated_eval,polynomial_map,eval_poly,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Function.comp_apply,mul_pow]
  ring

def firstInput (x : Point K) (f : R K) : Bin (Rat K) :=
  C (inc (axis K)) * X 0 + C (inc (axis K) * atNode x f) * X 1

def secondInput (x : Point K) (f : R K) : Bin (Rat K) :=
  C (inc (conic K)) * X 0 + C (inc (axis K) * ratio x + inc (conic K) * atNode x f) * X 1

theorem profile_eq [CharZero K] (x : Point K)
    (l : polynomial R' = Bridge.change (axis K) (conic K) (MvPolynomial.map C p)) (f : R K) :
    polynomial (profile x f R') = C (common x) * plug (firstInput x f) (secondInput x f) (MvPolynomial.map (scalar K) p) := by
  apply pair_ext
  intro a b
  rw [profile_value,l,Bridge.change_map,MvPolynomial.map_map,pair_change,map_mul,pair_const,pair_plug]
  simp only [firstInput,secondInput,map_add,map_mul,pair_const,pair_left,pair_right,scalar]
  have v : inc (axis K) * (a + atNode x f * b) = inc (axis K) * a + inc (axis K) * atNode x f * b := by ring
  have z : inc (axis K) * (ratio x * b) + inc (conic K) * (a + atNode x f * b) = inc (conic K) * a + (inc (axis K) * ratio x + inc (conic K) * atNode x f) * b := by ring
  rw [v,z]

end
end EPI.Incidence.Coble.Seam
