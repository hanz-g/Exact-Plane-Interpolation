import EPI.PlaneBlowupAway

/-! Restrictions to the exceptional line and to the two charts of the projectivized tangent plane. -/
namespace EPI.Incidence.Coble.PlaneBlowup
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {i a : Fin 2} {m : ℕ} {P₀ : Bin A} {b : A}
variable {w₀ v₀ : Fin 2 → K} {t₀ : K}

def fixed (i : Fin 2) (a t : K) (k : Fin 2) : K := if k = i then a else t

def restrict (i : Fin 2) (a : K) : R K →+* R K :=
  eval₂Hom C (fun k => if k = i then C a else X 1)

theorem restrict_C (i : Fin 2) (a b : K) : restrict i a (C b) = C b := eval₂Hom_C ..

theorem restrict_X (i k : Fin 2) (a : K) :
    restrict i a (X k) = if k = i then C a else X 1 := eval₂Hom_X' ..

theorem restrict_value (i : Fin 2) (a : K) (w : Fin 2 → K) (q : R K) :
    eval w (restrict i a q) = eval (fixed i a (w 1)) q := by
  induction q using MvPolynomial.induction_on with
  | C x => rw [restrict_C,eval_C,eval_C]
  | add f g h l => rw [map_add,map_add,h,l,map_add]
  | mul_X f k h =>
    rw [map_mul,map_mul,h,restrict_X,map_mul,eval_X]
    split <;> simp_all [fixed]

theorem restrict_partial (i : Fin 2) (a : K) (q : R K) :
    pderiv 1 (restrict i a q) = restrict i a (pderiv i.rev q) := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [restrict_C,pderiv_C,pderiv_C,map_zero]
  | add f g h l => rw [map_add,map_add,h,l,map_add,map_add]
  | mul_X f k h =>
    have b : pderiv 1 (restrict i a (X k)) = restrict i a (pderiv i.rev (X k)) := by
      rw [restrict_X,pderiv_X]
      fin_cases i <;>fin_cases k <;>simp
    rw [map_mul,pderiv_mul,h,b,pderiv_mul,map_add,map_mul,map_mul]

theorem restrict_monomial (i : Fin 2) (d : Fin 2 →₀ ℕ) (x : K) :
    restrict i 1 (monomial d x) = C x * X 1 ^ d i.rev := by
  have g := index_monomial x (d 0) (d 1)
  rw [index_eta] at g
  rw [g,map_mul,map_mul,restrict_C,map_pow,map_pow,restrict_X,restrict_X]
  fin_cases i <;> simp

theorem restrict_cut (i : Fin 2) (b : ∀ d ∈ q.support, m ≤ d.degree) :
    restrict 0 0 (cut i m q) = restrict i 1 (top m q) := by
  rw [cut,map_sum,top,homogeneousComponent_apply,map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d t
  rw [map_mul,map_mul,restrict_C,map_pow,map_pow,restrict_X,restrict_X,restrict_monomial]
  by_cases l : d.degree = m
  · simp [l]
  have r := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (b d t) (Ne.symm l))
  simp [l,zero_pow r]

theorem restrict_strict (i : Fin 2) (b : q ∈ markedIdeal p ^ m) :
    restrict 0 0 (strict p i m q) = restrict i 1 (top m (shift p q)) := by
  rw [strict,atPoint_eq]
  exact restrict_cut i fun d t => le_of_not_gt fun h => mem_support_iff.mp t (low b d h)

end
end EPI.Incidence.Coble.PlaneBlowup
