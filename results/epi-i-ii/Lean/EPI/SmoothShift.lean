import EPI.VaryComplete

/-! A single polynomial path records translation by an arbitrary scalar times a two-coordinate velocity, over an arbitrary commutative base. -/
namespace EPI.Incidence.Coble.Smoothing
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}

def atPoint (p : Fin 2 → A) : Bin A →+* Bin A :=
  eval₂Hom C (fun i => X i + C (p i))

theorem atPoint_C (p : Fin 2 → A) (c : A) : atPoint p (C c) = C c := eval₂Hom_C ..
theorem atPoint_X (p : Fin 2 → A) (i : Fin 2) :
    atPoint p (X i) = X i + C (p i) := eval₂Hom_X' ..

theorem atPoint_zero (P : Bin A) : atPoint 0 P = P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact atPoint_C _ _
  | add a b u v => rw [map_add,u,v]
  | mul_X a i u => rw [map_mul,u,atPoint_X,Pi.zero_apply,map_zero,add_zero]

theorem atPoint_map (ρ : A →+* B) (p : Fin 2 → A) (P : Bin A) :
    MvPolynomial.map ρ (atPoint p P) = atPoint (ρ ∘ p) (MvPolynomial.map ρ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [atPoint_C,map_C]
  | add a b u v => simp only [map_add,u,v]
  | mul_X a i u => simp only [map_mul,u,atPoint_X,map_X,map_add,map_C,Function.comp_apply]

theorem atPoint_eq (b : K × K) (f : R K) : atPoint (markCoordinate b) f = shift b f := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [atPoint_C,shift_C]
  | add a b u v => rw [map_add,map_add,u,v]
  | mul_X a i h => rw [map_mul,map_mul,h,atPoint_X,shift_X]

def move (h : A) (U : Fin 2 → A) : A × A := (h * U 0,h * U 1)

theorem move_coord (h : A) (U : Fin 2 → A) :
    markCoordinate (move h U) = fun i => h * U i := by
  funext i
  fin_cases i <;> rfl

end
end EPI.Incidence.Coble.Smoothing
