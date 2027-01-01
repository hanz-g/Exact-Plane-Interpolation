import EPI.MarkedMeetChange

/-! Lift an arbitrary list of polynomial equations in finitely many variables by one order in the base parameter, using only the special-fiber differential. -/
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
variable {C₀ : ι → MvPolynomial (Fin n) (PowerSeries K)}

def OntoRows (C₀ : ι → MvPolynomial (Fin n) (PowerSeries K)) (u : Fin n → K) :=
  Function.Surjective fun v : Fin n → K => fun i =>
    Image.diff u (MvPolynomial.map PowerSeries.constantCoeff (C₀ i)) v

def Through (C₀ : ι → MvPolynomial (Fin n) (PowerSeries K)) (u : Fin n → K)
    (m : ℕ) (x : Fin n → PowerSeries K) :=
  PowerSeries.constantCoeff ∘ x = u ∧ ∀ i, PowerSeries.X ^ m ∣ eval x (C₀ i)

theorem step (t : OntoRows C₀ u) (l : 0 < m) (d : Through C₀ u m y₁) :
    ∃ y, Through C₀ u (m+1) y ∧ Van (PowerSeries.X ^ m) (y-y₁) := by
  obtain ⟨v,e⟩ := t (fun i => -PowerSeries.coeff m (eval y₁ (C₀ i)))
  let y := fun i => y₁ i + PowerSeries.X^m * PowerSeries.C (v i)
  have c (i) : Implicit.Change m (y₁ i) (y i) (vary u v i) := by
    rw [← d.1];exact Implicit.Change.bump ..
  have b := funext fun i => (c i).keep l
  refine ⟨y,⟨b.trans d.1,fun i => ?_⟩,fun i => (c i).diff⟩
  have a := change_value l c (C₀ i)
  rw [aeval_jet] at a
  apply Implicit.vanish_next
  · simpa using dvd_add a.diff (d.2 i)
  have k := a.coeff_eq
  rw [jet_snd] at k
  exact k.trans (add_eq_zero_iff_eq_neg.mpr (by rw [show Image.diff u _ v = _ from congrFun e i,neg_neg]))

def Stage (C₀ : ι → MvPolynomial (Fin n) (PowerSeries K)) (u : Fin n → K) (m : ℕ) :=
  {x // Through C₀ u (m+1) x}

def tower (t : OntoRows C₀ u) (b : Stage C₀ u 0) : (m : ℕ) → Stage C₀ u m
  | 0 => b
  | m+1 => ⟨(step t (Nat.succ_pos m) (tower t b m).property).choose,
      (step t (Nat.succ_pos m) (tower t b m).property).choose_spec.1⟩

end
end EPI.Incidence.Coble.MarkedMeet
