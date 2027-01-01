import EPI.SeamScale

/-! A triangular change of a binary form and its coefficient vector. The convention is that an index i represents X to the power m-i and Y to the power i. -/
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

def slide (c : A) := plug (X 0 + C c * X 1) (X 1)
def translated (c : A) (u : Fin (m+1) → A) (i : Fin (m+1)) :=
  (slide c (polynomial u)).coeff (exponent i)

theorem slide_hom (c : A) (t : P.IsHomogeneous m) : (slide c P).IsHomogeneous m := by
  simpa only [slide,one_mul] using plug_hom t
    ((isHomogeneous_X A (0:Fin 2)).add ((isHomogeneous_X A 1).C_mul c))
    (isHomogeneous_X A (1:Fin 2))

theorem pair_slide (c a b : A) (P : Bin A) :
    Bridge.atPair a b (slide c P) = Bridge.atPair (a+c*b) b P := by
  simp [slide,pair_plug]

theorem translated_poly (c : A) (u : Fin (m+1) → A) :
    polynomial (translated c u) = slide c (polynomial u) :=
  expand (slide_hom c (poly_hom _))

theorem translated_eval (c : A) (u : Fin (m+1) → A) (a b : A) :
    Bridge.atPair a b (polynomial (translated c u)) =
      ∑ i, u i * (a+c*b)^i.rev.val * b^i.val := by
  rw [translated_poly,pair_slide,eval_poly]

theorem polynomial_map (φ : A →+* T) (u : Fin (m+1) → A) :
    MvPolynomial.map φ (polynomial u) = polynomial (φ ∘ u) := by
  simp [polynomial,binary_monomial]

theorem slide_map (φ : A →+* T) (P : Bin A) (c : A) :
    MvPolynomial.map φ (slide c P) = slide (φ c) (MvPolynomial.map φ P) := by
  have l : (MvPolynomial.map φ).comp (slide c) =
      (slide (φ c)).comp (MvPolynomial.map φ) := by
    ext i
    · simp [slide,plug]
    · fin_cases i <;> simp [slide,plug]
  exact DFunLike.congr_fun l P

theorem translated_map (φ : A →+* T) (c : A) (u : Fin (m+1) → A) :
    φ ∘ translated c u = translated (φ c) (φ ∘ u) := by
  funext i
  have r := congrArg (fun p : Bin T => p.coeff (exponent i))
    (polynomial_map φ (translated c u))
  rw [translated_poly,slide_map,polynomial_map,← translated_poly,coeff_poly,coeff_poly] at r
  exact r.symm

end
end EPI.Incidence.Coble.Seam
