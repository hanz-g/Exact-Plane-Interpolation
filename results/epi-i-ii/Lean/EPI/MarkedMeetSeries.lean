import EPI.MarkedMeetStep

/-! Pointwise completion gives a common zero over the original power-series ring. Unramified extensions of the parameter are unnecessary. -/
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

theorem zero_stage (a : ∀ i, eval u (MvPolynomial.map PowerSeries.constantCoeff (C₀ i)) = 0) :
    Through C₀ u 1 (PowerSeries.C ∘ u) := by
  have e : PowerSeries.constantCoeff ∘ (PowerSeries.C ∘ u) = u :=
    funext fun i => PowerSeries.constantCoeff_C (u i)
  refine ⟨e,fun i => ?_⟩
  rw [pow_one,PowerSeries.X_dvd_iff,residue_eval,e,a]

theorem to_limit (t : OntoRows C₀ u) (b : Stage C₀ u 0) :
    ∃ y, PowerSeries.constantCoeff ∘ y = u ∧ ∀ i, eval y (C₀ i) = 0 := by
  have w (m : ℕ) : Van (PowerSeries.X ^ m) ((tower t b (m+1)).val - (tower t b m).val) := by
    rw [tower]
    exact (step t (Nat.succ_pos m) (tower t b m).property).choose_spec.2.weaken
      (pow_dvd_pow _ (Nat.le_succ m))
  obtain ⟨y,k⟩ := (series_complete K).pointwise (u:=fun n => (tower t b n).val) w
  have a := k 1
  rw [pow_one] at a
  refine ⟨y,((Implicit.residue K).same a).trans (tower t b 1).property.1,fun i => ?_⟩
  apply (series_complete K).sep
  intro n
  have s := stable_value (Nat.succ_pos n) (k (n+1)) (C₀ i)
  have e := (tower t b (n+1)).property.2 i
  have z := dvd_trans (pow_dvd_pow _ (Nat.le_succ (n+1))) e
  apply dvd_trans (pow_dvd_pow _ (Nat.le_succ n))
  simpa using dvd_add s z

theorem solve_rows (t : OntoRows C₀ u)
    (a : ∀ i, eval u (MvPolynomial.map PowerSeries.constantCoeff (C₀ i)) = 0) :
    ∃ y, PowerSeries.constantCoeff ∘ y = u ∧ ∀ i, eval y (C₀ i) = 0 :=
  to_limit t ⟨_,zero_stage a⟩

end
end EPI.Incidence.Coble.MarkedMeet
