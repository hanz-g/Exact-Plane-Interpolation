import EPI.SmoothShift

/-! Polynomial divided differences in the displacement parameter commute with every change of coefficient ring. -/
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

def path (U : Fin 2 → A) : Bin A →+* Polynomial (Bin A) :=
  eval₂Hom (Polynomial.C.comp C) (fun i =>
    Polynomial.C (X i) + Polynomial.X * Polynomial.C (C (U i)))

theorem path_C (U : Fin 2 → A) (c : A) : path U (C c) = Polynomial.C (C c) :=
  eval₂Hom_C ..

theorem path_X (U : Fin 2 → A) (i : Fin 2) :
    path U (X i) = Polynomial.C (X i) + Polynomial.X * Polynomial.C (C (U i)) :=
  eval₂Hom_X' ..

theorem path_eval (h : A) (U : Fin 2 → A) (P : Bin A) :
    Polynomial.eval (C h) (path U P) = atPoint (markCoordinate (move h U)) P := by
  rw [move_coord]
  induction P using MvPolynomial.induction_on with
  | C c => rw [path_C,Polynomial.eval_C,atPoint_C]
  | add a b u v => rw [map_add,Polynomial.eval_add,u,v,map_add]
  | mul_X a i b =>
    rw [map_mul,Polynomial.eval_mul,b,path_X,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_X,map_mul,atPoint_X,map_mul]

theorem path_zero (U : Fin 2 → A) (P : Bin A) : (path U P).coeff 0 = P := by
  rw [Polynomial.coeff_zero_eq_eval_zero,← map_zero (C (R:=A) (σ:=Fin 2)),path_eval,
    move_coord,show (fun i => 0 * U i) = (0 : Fin 2 → A) by funext i; exact zero_mul _,atPoint_zero]

theorem path_map (ρ : A →+* B) (U : Fin 2 → A) (P : Bin A) :
    Polynomial.map (MvPolynomial.map ρ) (path U P) = path (ρ ∘ U) (MvPolynomial.map ρ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [path_C]
  | add a b u v => simp only [map_add,Polynomial.map_add,u,v]
  | mul_X a i b => simp [map_mul,b,path_X]

def secant (h : A) (U : Fin 2 → A) (P : Bin A) : Bin A :=
  Polynomial.eval (C h) (path U P).divX

theorem secant_map (ρ : A →+* B) (h : A) (U : Fin 2 → A) (P : Bin A) :
    MvPolynomial.map ρ (secant h U P) = secant (ρ h) (ρ ∘ U) (MvPolynomial.map ρ P) := by
  have t : Polynomial.map (MvPolynomial.map ρ) (path U P).divX =
      (Polynomial.map (MvPolynomial.map ρ) (path U P)).divX := by
    ext n
    rw [Polynomial.coeff_map,Polynomial.coeff_divX,Polynomial.coeff_divX,Polynomial.coeff_map]
  rw [secant,← Polynomial.eval_map_apply,t,path_map,map_C]
  rfl

theorem secant_identity (h : A) (U : Fin 2 → A) (P : Bin A) :
    atPoint (markCoordinate (move h U)) P = P + C h * secant h U P := by
  have t := congrArg (Polynomial.eval (C h)) (Polynomial.X_mul_divX_add (path U P))
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    path_zero,path_eval,add_comm] at t
  exact t.symm

end
end EPI.Incidence.Coble.Smoothing
