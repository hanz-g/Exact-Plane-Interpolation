import EPI.ImplicitSeriesInverse

/-! On a fixed frame the full normalized marked incidence is a single formal parameter. This records the actual unexpanded tests and the specializations, for all choices of a four-point frame. -/
namespace EPI.Incidence.Coble.Germ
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
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {dx : Motion K} {τ : Fin 4 ↪ Ten}
variable {v' : Ten → L × L} {f' p' : R L}
variable {Z V : Variables → K} {H : Chart}

open Deform

variable {g₀ : R K} {i : Column n} {Y : Values K a}

variable {ρ : A →+* K} {al : K →+* A} {I : Ideal A}
variable {W W' : Variables → A} {k : Ten × Fin 2}

theorem Regular.unique_series (h : Regular H Z k) (u : PowerSeries K)
    (t : PowerSeries.constantCoeff u = Z (.inl k)) :
    ∃! W, PowerSeries.constantCoeff ∘ W = Z ∧ W (.inl k) = u ∧
      OnLocus H .both PowerSeries.C Z W := by
  obtain ⟨W,b,l⟩ := h.series u t
  refine ⟨W,⟨b,l⟩,fun U g => Implicit.series_unique h.2.1 b g.1 ?_⟩
  exact ((output_iff _ _ _ _ _ _ _).mpr g.2).trans
    ((output_iff _ _ _ _ _ _ _).mpr l).symm

structure Disk (π : Place T K L) (x : Point K) (v : Ten → L × L) (f p : R L)
    (τ : Fin 4 ↪ Ten) (H : Chart) (k : Ten × Fin 2) : Prop where
  marked : MarkedResult π x v f p
  frame : H.four = τ
  normalized : Good H f p
  jacobian : Function.Surjective (derivative H (coordinates v f p))
  parameter : Regular H (coordinates v f p) k

theorem charts (t : MarkedResult π (point e) v' f' p') (τ : Fin 4 ↪ Ten) :
    ∃ H k, Disk π (point e) v' f' p' τ H k := by
  obtain ⟨H,l,b⟩ := normalized t τ
  obtain ⟨k,h⟩ := parameter t b
  exact ⟨H,k,t,l,b,rank t b,h⟩

theorem geometric_disk [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f p, ∀ τ, ∃ H k, Disk (standard K) (point e) v f p τ H k := by
  obtain ⟨v,f,p,t⟩ := geometric_marked e
  exact ⟨v,f,p,charts t⟩

theorem complex_disk :
    ∃ v f p, ∀ τ, ∃ H k, Disk (standard ℂ) (Marked.marked ℂ) v f p τ H k :=
  geometric_disk _

end
end EPI.Incidence.Coble.Germ
