import EPI.FastCurveTranslation
import EPI.FastCurveInverse

/-! The true multiplicity at the moving first mark forces excess contact after the same substitution on the two branches. -/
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

theorem moving_ends (arc : Arc π) (zero : Related π 0 arc.step)
    (u₀ : Related π 0 p₁.1) (u₁ : Related π 0 p₁.2)
    (t : Coeff π j j') (e₀ : Nodal x j) (e₁ : j' ∈ markedIdeal (0,0) ^ 2)
    (b : Coeff π f f') (c : shift p₁ j' = j' + C arc.step * f')
    (y : ∀ i, Coeff π (W i) (W' i)) (l : assemble j' arc.step W' ∈ markedIdeal p₁ ^ n) :
    Ends x f W n := by
  have a : shift p₁ (assemble j' arc.step W') ∈ markedIdeal (0,0) ^ n := by
    rw [marked_iff] at l ⊢
    intro s r b
    rw [unshift]
    exact l s r b
  rw [shifted c] at a
  intro i
  obtain ⟨q,r⟩ := local_orders arc zero (Related.zero π) (Related.zero π) t e₀.order e₁
    (translated_first b y u₀ u₁) a i
  have d := along_of_mem e₀.chart r
  rwa [map_add,map_mul,e₀.vanishes,zero_mul,add_zero] at d

end
end EPI.Incidence.Coble.FastCurve
