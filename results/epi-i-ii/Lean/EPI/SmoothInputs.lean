import EPI.SmoothDerivative

/-! Compatibility of input coordinates with specialization and recovery of the two blocks of the Jacobian. -/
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

structure Specializes (π : Place T K L) (s : Data K) (t : Data L) : Prop where
  marks : MarkedPair π s.sites t.sites
  equation : Coeff π s.sextic t.sextic
  velocity : ∀ i, Related π (s.velocity i) (t.velocity i)
  layers : ∀ i, Coeff π (s.layers i) (t.layers i)
  aux : ∀ i, Coeff π (s.aux i) (t.aux i)

theorem Specializes.inputs (l : Specializes π s t) (i : Input) :
    Related π (encode s i) (encode t i) := by
  cases i with
  | site i k =>
    fin_cases k
    · exact (l.marks i.succ).1
    exact (l.marks i.succ).2
  | sextic i => exact l.equation _
  | velocity i => exact l.velocity _
  | constant => exact l.layers 0 0
  | layer i => exact l.layers _ _
  | auxiliary i => exact l.aux _ _

def Tangent (arc : Arc π) (s : Data K) (t : Data L) (z : Input → K) :=
  ∀ i, Lead arc (s.total 0 i) (jacobian s z i) (t.total 0 i)

theorem Specializes.tangent (l : Specializes π s t) (arc : Arc π)
    (b : Bounded s) (k : Bounded t) : ∃ z, Tangent arc s t z :=
  differentiate arc b k l.inputs

theorem Tangent.old (h : Tangent arc s t z) (i : Old) :
    Lead arc (s.old i) (horizontal s z i) (t.old i) := h (.inl i)

theorem Tangent.zero (h : Tangent arc s t z) (l : t.old = 0) : horizontal s z = 0 := by
  funext i
  have k := h.old i
  rw [l,Pi.zero_apply] at k
  exact k.vanish

theorem Tangent.near (h : Tangent arc s t z) (i : Row Seam.sizes) :
    Lead arc (s.near 0 i) (vertical s z i) (t.near 0 i) := h (.inr i)

theorem Tangent.read (h : Tangent arc s t z) {dy : Levels → R K}
    (l : ∀ i, Expansion arc (s.rows 0 i) (dy i) (t.rows 0 i)) :
    vertical s z = readRows Seam.sizes dy := by
  funext i
  exact lead_unique (h.near i) (l i.1 (slot i.2))

end
end EPI.Incidence.Coble.Smoothing
