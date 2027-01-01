import EPI.SeamReconstructTriple

/-! After quotient by h both surface and curve equations are exactly the ones used in the central chart computations. All coordinate images are fixed. -/
namespace EPI.Incidence.Coble.Reconstruct
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.SeamAffine
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

variable {d₀ : Bin K} {i : Face}

variable {p : Plane K →+* A} {ρ : Ambient K →+* A}

def equationAtZero (S : Expansion K m) : Face → Polynomial (Bin K)
  | .old => C (residualBase S)*X
  | .bridge => -C (residualBase S)

abbrev ClosedChart (S : Expansion K m) (i : Face) := Hyp (sectionMap S i (vertical K))

def closedMap (S : Expansion K m) (i : Face) : Ambient K →+* ClosedChart S i :=
  reducePair (vertical K) (space i S) (divisor i S)

abbrev Display (S : Expansion K m) (i : Face) :=
  SliceRing (equationAtZero S i) (chartForm i (residualRows S))

def displayMap (S : Expansion K m) (i : Face) : Polynomial (Bin K) →+* Display S i :=
  SeamFlat.push _ _

theorem closed_presentation (S : Expansion K m) (i : Face) :
    ∃ e : ClosedChart S i ≃+* Display S i,
      ∀ x, e (closedMap S i x) = displayMap S i (SeamFlat.residue K x) := by
  have k : SeamFlat.residue K (space i S) = equationAtZero S i := by
    cases i
    · exact space_old _
    exact space_bridge _
  have p := after_reduction (specializes K) (space i S) (divisor i S)
  rw [k,divisor_spec] at p
  exact p

theorem closed_coordinates (S : Expansion K m) (i : Face) :
    ∃ e : ClosedChart S i ≃+* Display S i,
      (∀ p, e (closedMap S i (C p)) =
        displayMap S i (C (MvPolynomial.map PowerSeries.constantCoeff p))) ∧
      e (closedMap S i X) = displayMap S i X := by
  obtain ⟨e,q⟩ := closed_presentation S i
  have x : SeamFlat.residue K X = X := Polynomial.map_X _
  exact ⟨e,fun p => by rw [q,SeamFlat.residue_constant],by rw [q,x]⟩
end
end EPI.Incidence.Coble.Reconstruct
