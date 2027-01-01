import EPI.SmoothRay

/-! Affine input curves with moving old points, a variable sextic, all plane layers, and auxiliary corrections. The velocity of the external displacement can be kept fixed for these variations. -/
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


def adjust (σ : PowerSeries K →+* L) (s : Data K) (dx : Motion K)
    (dj : R K) (dw dg : Levels → R K) : Data L where
  sites := linearArc σ s.sites dx
  sextic := ray σ s.sextic dj
  velocity := constMap σ ∘ s.velocity
  layers := fun i => ray σ (s.layers i) (dw i)
  aux := fun i => ray σ (s.aux i) (dg i)

structure Permitted (dx : Motion K) (dj : R K) (dw dg : Levels → R K) : Prop where
  still : dx 0 = 0
  degree : dj.totalDegree ≤ 6
  constant : ∃ c, dw 0 = C c
  layers : ∀ i, (dw i).totalDegree ≤ 6*i.val+1
  aux : ∀ i, Short (Seam.sizes i) (dg i)

theorem adjust_special (a : Function.Injective σ) (s : Data K)
    (dx : Motion K) (dj : R K) (dw dg : Levels → R K) :
    Specializes (seriesPlace a) s (adjust σ s dx dj dw dg) :=
  ⟨(line_motion a _ _).marks,(ray_expands a _ _).coeffs,
    fun i => (Deform.series_constants a (s.velocity i)).related,
    fun _ => (ray_expands a _ _).coeffs,fun _ => (ray_expands a _ _).coeffs⟩

theorem Permitted.bound (l : Permitted dx dj dw dg) (σ : PowerSeries K →+* L)
    (t : Center x j u w g) : Bounded (adjust σ (base x j u w g) dx dj dw dg) := by
  refine ⟨?_,ray_bound σ t.bound.degree l.degree,?_,fun i =>
    ray_bound σ (t.bound.layers i) (l.layers i),fun i => ray_short σ (t.jets i).short (l.aux i)⟩
  · simp [adjust,base,linearArc,first_site,l.still,Normal.path]
  obtain ⟨c,b⟩ := l.constant
  change ∃ d, ray σ (w 0) (dw 0) = X 0 + C d
  rw [t.line,b,ray_line]
  exact ⟨_,rfl⟩

theorem Permitted.tangent (l : Permitted dx dj dw dg) (a : Function.Injective σ)
    (t : Center x j u w g) : ∃ z, Tangent (seriesArc a) (base x j u w g)
      (adjust σ (base x j u w g) dx dj dw dg) z :=
  (adjust_special a _ _ _ _ _).tangent _ t.bound (l.bound _ t)

end
end EPI.Incidence.Coble.Smoothing
