import EPI.FastSmoothPair

/-! One step of implicit lifting with arbitrary power-series coefficients. Corrections are made only to the point, leaving the two equations and every mark fixed. -/
namespace EPI.Incidence.Coble.MarkedMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {w₀ : Fin 2 → K} {Z₀ : Fin 2 → L}
variable {ζ ξ : Fin 2 → PowerSeries K} {Q : MvPolynomial (Fin n) (PowerSeries K)}
variable {y₁ y₂ : Fin n → PowerSeries K}
open EPI.Incidence.Implicit

theorem change_value (l : 0 < m)
    (t : ∀ i, Implicit.Change m (y₁ i) (y₂ i) (vary u v i))
    (Q : MvPolynomial (Fin n) (PowerSeries K)) :
    Implicit.Change m (eval y₁ Q) (eval y₂ Q)
      (aeval (vary u v) (MvPolynomial.map PowerSeries.constantCoeff Q)) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [eval_C,eval_C,map_C,aeval_C]
    exact Implicit.Change.fixed m c
  | add f g h k =>
    rw [map_add,map_add,map_add,map_add]
    exact h.add k
  | mul_X f i h =>
    rw [map_mul,map_mul,map_mul,map_mul,map_X,aeval_X,eval_X,eval_X]
    exact h.mul l (t i)

theorem stable_value (l : 0 < m) (e : Van (PowerSeries.X ^ m) (y₂-y₁))
    (Q : MvPolynomial (Fin n) (PowerSeries K)) :
    PowerSeries.X ^ m ∣ eval y₂ Q - eval y₁ Q := by
  have a (i) : ∃ c, Implicit.Change m (y₁ i) (y₂ i)
      (jet (PowerSeries.constantCoeff (y₁ i)) c) := by
    obtain ⟨p,z⟩ := e i
    exact ⟨PowerSeries.constantCoeff p,rfl,p,by rw [← z,Pi.sub_apply];abel,rfl⟩
  choose c h using a
  exact (change_value (u:=PowerSeries.constantCoeff ∘ y₁) (v:=c) l h Q).diff

theorem residue_eval (Q : MvPolynomial (Fin n) (PowerSeries K)) (x : Fin n → PowerSeries K) :
    PowerSeries.constantCoeff (eval x Q) =
      eval (PowerSeries.constantCoeff ∘ x) (MvPolynomial.map PowerSeries.constantCoeff Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add f g h k => simp only [map_add,h,k]
  | mul_X f i h => simp only [map_mul,h,map_X,eval_X,Function.comp_apply]

end
end EPI.Incidence.Coble.MarkedMeet
