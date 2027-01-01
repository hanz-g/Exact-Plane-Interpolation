import EPI.SmoothGlobal

/-! With all old points and the sextic fixed, the local rows are exactly linear in the layers and auxiliary coefficients, even before truncation. -/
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


open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {z : Input → K} {dx : Motion K}

variable {j' : R L} {v' : Ten → L × L} {u' : Fin 2 → L} {w' : Levels → R L}
variable {dy : Levels → R K}


variable {dj : R K} {dw dg : Levels → R K} {a : Div}


theorem direction_map (φ : K →+* L) (u : Fin 2 → K) (j : R K) :
    MvPolynomial.map φ (direction u j) =
      direction (φ ∘ u) (MvPolynomial.map φ j) := by
  simp only [direction,map_sum,map_mul,map_C,pderiv_map,Function.comp_apply]

theorem translate_ray (σ : PowerSeries K →+* L)
    (f : R K) (w dw : Levels → R K) (i : Levels) :
    translated (MvPolynomial.map (constMap σ) f) (fun k => ray σ (w k) (dw k)) i =
      ray σ (translated f w i) (translated f dw i) := by
  let ρ := MvPolynomial.map (σ:=Fin 2) (constMap σ)
  have k : (fun j => ray σ (w j) (dw j)) = ρ ∘ w + σ PowerSeries.X • (ρ ∘ dw) := rfl
  rw [k,translated_add,translated_smul,← translated_map,← translated_map]
  rfl

theorem ray_sub (σ : PowerSeries K →+* L) (f p j r q : R K) :
    ray σ f p - MvPolynomial.map (constMap σ) j * ray σ r q =
      ray σ (f - j*r) (p - j*q) := by
  simp only [ray,map_sub,map_mul,smul_sub,mul_add,mul_smul_comm]
  abel

theorem rows_ray (σ : PowerSeries K →+* L) (s : Data K) (dw dg : Levels → R K) (i) :
    (adjust σ s 0 0 dw dg).rows 0 i =
      ray σ (s.rows 0 i) (fixedRows s.sextic (direction s.velocity s.sextic) dw dg i) := by
  rw [center_rows,center_rows]
  simp only [adjust,ray_zero,fixedRows,← direction_map,translate_ray,ray_sub]

theorem fixed_derivative (h : Function.Injective σ)
    (t : Tangent (seriesArc h) s (adjust σ s 0 0 dw dg) z) :
    vertical s z = readRows Seam.sizes
      (fixedRows s.sextic (direction s.velocity s.sextic) dw dg) := by
  apply t.read
  intro i
  rw [rows_ray]
  exact ray_expands h _ _

end
end EPI.Incidence.Coble.Smoothing
