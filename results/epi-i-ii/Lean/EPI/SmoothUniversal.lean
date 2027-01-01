import EPI.SmoothEquations

/-! A single finite system over the integers. Evaluation, including the value on the central fiber, agrees with the geometric equations over every commutative ring. -/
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

variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}


variable {b c : Data A} {s : Data K} {t : Data L}


theorem map_adjustment (ρ : A →+* B) (j h : A) (g : Levels → A) (i : Levels) :
    ρ (adjustment j h g i) = adjustment (ρ j) (ρ h) (ρ ∘ g) i := by
  simp only [adjustment,following,map_sub,map_mul,Function.comp_apply]
  split <;> simp

theorem rows_map (ρ : A →+* B) (b : Data A) (h : A) :
    MvPolynomial.map ρ ∘ b.rows h = (b.map ρ).rows (ρ h) := by
  funext i
  have a := congrFun (translated_map (MvPolynomial.map ρ) (secant h b.velocity b.sextic)
    (b.transported h)) i
  rw [transported_map,secant_map,Function.comp_apply] at a
  rw [Function.comp_apply,Data.rows,map_add,a,map_adjustment,map_C]
  rfl

theorem near_map (ρ : A →+* B) (b : Data A) (h : A) :
    ρ ∘ b.near h = (b.map ρ).near (ρ h) := by
  funext i
  simp only [Function.comp_apply,Data.near,extract,pack,← coeff_map,
    ← rows_map,Function.comp_apply]

theorem total_map (ρ : A →+* B) (b : Data A) (h : A) :
    ρ ∘ b.total h = (b.map ρ).total (ρ h) := by
  funext i
  cases i with
  | inl i => exact congrFun (old_map ρ b) i
  | inr i => exact congrFun (near_map ρ b h) i

def equations : Output → Implicit.Expression Input :=
  (decode (fun i => X (some i))).total (X none)

theorem evaluate (a : Input → A) (h : A) :
    Implicit.run equations h a = (decode a).total h := by
  let g := Implicit.atValue h a
  change g ∘ (decode (fun i => X (some i))).total (X none) = _
  rw [total_map,decode_map]
  have t : g ∘ (fun i => X (some i)) = a := funext (Implicit.input h a)
  rw [t,show g (X none) = h from Implicit.param h a]

theorem Bounded.evaluate (l : Bounded b) (h : A) :
    Implicit.run equations h (encode b) = b.total h := by
  rw [Smoothing.evaluate,l.recover]

end
end EPI.Incidence.Coble.Smoothing
