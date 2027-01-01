import EPI.FastCurveTrace

/-! The translated layer coefficients reduce functorially. Work in a centered chart at the moving first mark. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {S : Finset (Fin 9)} {δ : ℕ}
variable {i : Fin 9} {z : Pairs}
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

variable {k : ℕ} {H₀ : H 3 K}
variable {Z : Fin (m+1) → R K} {α β : Seam.Rat K}

theorem translated_coeff (l : Coeff π f f') (p : ∀ i, Coeff π (W i) (W' i)) (i : Fin (m+1)) :
    Coeff π (translated f W i) (translated f' W' i) := by
  have y := Deform.translated_rel (w:=inc ∘ W) (w':=inc ∘ W')
    (Deform.include_rel l) (fun i => Deform.include_rel (p i)) i
  rw [← translated_map,← translated_map] at y
  exact Deform.RatRel.extract y

theorem shifted (a : shift p₀ j = j + C h₀ * f) :
    shift p₀ (assemble j h₀ W) = assemble j h₀ (translated f (shift p₀ ∘ W)) := by
  rw [assemble,assemble,translated_eval,eval_poly]
  simp only [map_sum,map_mul,map_pow,shift_C,a,Function.comp_apply,mul_comm (C h₀) f]

theorem translated_first (l : Coeff π f f') (p : ∀ i, Coeff π (W i) (W' i))
    (a : Related π 0 p₁.1) (b : Related π 0 p₁.2) (i : Fin (m+1)) :
    Coeff π (translated f W i) (translated f' (shift p₁ ∘ W') i) := by
  refine translated_coeff l (fun k => ?_) i
  have h := (p k).translated (v:=fun _ => (0,0)) (w:=fun _ => p₁) (fun _ => ⟨a,b⟩) 0
  rw [unshift] at h
  exact h

end
end EPI.Incidence.Coble.FastCurve
