import EPI.TransverseLow

/-! The telescoping identity with arbitrary jet targets over a possibly nonreduced base. -/
namespace EPI.Incidence.Coble.Transverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {X₀ z : Input → K} {dx : Motion K} {w₀ : Ten → D K × D K}
variable {s' : Data (D K)} {Y : Output → K}
variable {Q : Bin A} {W G : Levels → Bin A}

def combineAt (P : Bin A) (h : A) (W : Levels → Bin A) :=
  Bridge.atPair P (C h) (polynomial W)

def terminal (P : Bin A) : Levels → Bin A := Pi.single (Fin.last 11) P

theorem terminal_eval (P Q : Bin A) (h : A) :
    combineAt P h (terminal Q) = Q * C h ^ 11 := by
  rw [combineAt,eval_poly,sum_eq_single (Fin.last 11)]
  · simp [terminal]
  · intro i _ d
    simp only [terminal,Pi.single_eq_of_ne d,zero_mul]
  simp

theorem combineAt_sub (P : Bin A) (h : A) (W G : Levels → Bin A) :
    combineAt P h (W-G) = combineAt P h W - combineAt P h G := by
  simp only [combineAt,eval_poly,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem combineAt_map (ρ : A →+* B) (P : Bin A) (h : A) (W : Levels → Bin A) :
    MvPolynomial.map ρ (combineAt P h W) =
      combineAt (MvPolynomial.map ρ P) (ρ h) (MvPolynomial.map ρ ∘ W) := by
  simp only [combineAt,eval_poly,map_sum,map_mul,map_pow,map_C,Function.comp_apply]

theorem combineAt_translate (x : Fin 2 → A) (P : Bin A) (h : A) (W : Levels → Bin A) :
    Smoothing.atPoint x (combineAt P h W) =
      combineAt (Smoothing.atPoint x P) h (Smoothing.atPoint x ∘ W) := by
  simp only [combineAt,eval_poly,map_sum,map_mul,map_pow,atPoint_C,Function.comp_apply]

theorem moving_identity (b : Data A) (h : A) (a : b.aux 0 = 0) :
    Smoothing.atPoint (markCoordinate (move h b.velocity)) (combineAt b.sextic h b.layers) =
      combineAt b.sextic h (b.rows h) := by
  rw [combineAt_translate,secant_identity,combineAt,combineAt]
  unfold Data.rows
  rw [combine _ _ a,translated_eval,eval_poly]
  simp only [Data.transported,mul_comm (C h) (secant h b.velocity b.sextic)]

theorem propagate (u : Low 2 P) (l : ℕ → ℕ) (h : A)
    (b : ∀ i, Low (l i.val) (W i - terminal Q i))
    (r : ∀ i : Levels, n ≤ l i.val + 2*i.rev.val) :
    Low n (combineAt P h W - Q * C h ^ 11) := by
  rw [← terminal_eval P Q h,← combineAt_sub,combineAt,eval_poly]
  apply Low.summed
  intro i
  have w := (b i).mul (u.pow i.rev.val)
  have t : Low 0 (C h ^ i.val) := by simp [Low]
  exact (w.mul t).relax (by rw [add_zero];exact r i)

end
end EPI.Incidence.Coble.Transverse
