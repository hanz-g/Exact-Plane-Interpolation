import EPI.SeamCenterMeetTransverse

/-! Simultaneous lifting of the two actual equations is unique on every nilpotent thickening, with no constraint on the base parameter beyond its vanishing residue. -/
namespace EPI.Incidence.Coble.CenterMeet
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
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Torsion
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {ρ : Plane K →+* A} {k t : A} {S T : Expansion K m}

variable {i j l : Patch} {d : ℕ}

variable {z : Fin 2 → K} {a₀ b₀ : K} {g : Plane K}
variable {D : Expansion K 11} {E : Expansion K 1}

variable {D' : Expansion K 11} {E' : Expansion K 1}
variable {R₀ U : Levels → Bin K} {U' : Levels → Bin (Geometric K)}
variable {j' r' : Bin (Geometric K)}

variable {f g₀ : Bin K} {p : K × K} {r i₀ : Fin 2}

open FastCurve
variable {y₀ : Input → PowerSeries K} {P₀ : Fin 2 → Geometric K}
variable {F₀ : H 3 K} {O : Ten → Geometric K × Geometric K}
variable {X₀ : Fin 2 → Geometric K} {u₀ : Fin 2 → K}
variable {q₀ : Bin (Geometric K)} {c : Geometric K}

variable {J₀ : Ten} {r₀ : Fin 9}

variable {π : A →+* K} {α : K →+* A} {φ : PowerSeries K →+* A}

theorem reduction (S : Expansion K m) :
    MvPolynomial.map PowerSeries.constantCoeff (whole S) =
      residualRows S 0 * residualBase S ^ m :=
  original_map PowerSeries.constantCoeff_X S.base S.layer

theorem lifted_contact [CharZero K] [IsAlgClosed K] (V : Cover Y s) :
    NodeLocal.Contact 0 (MvPolynomial.map PowerSeries.constantCoeff (whole (Y.first 1)))
      (MvPolynomial.map PowerSeries.constantCoeff (whole (V.slow.first 1))) := by
  rw [reduction,reduction]
  apply independent_units (central_transverse V)
  · rw [map_pow]
    exact pow_ne_zero _ (first_off V)
  rw [map_pow,pow_one,residualBase,(V.slow.first_eq 1).base]
  exact first_off V

theorem unique_pair [CharZero K] [IsAlgClosed K] (V : Cover Y s)
    (l : MarkedSlice.Thick π α) (h : π.comp φ = PowerSeries.constantCoeff) :
    ∃! x, π ∘ x = 0 ∧ eval x (MvPolynomial.map φ (whole (Y.first 1))) = 0 ∧
      eval x (MvPolynomial.map φ (whole (V.slow.first 1))) = 0 := by
  have d := lifted_contact V
  apply NodeLocal.inverse l
  · rw [MvPolynomial.map_map,MvPolynomial.map_map,h]
    exact d.trans
  · rw [map_zero,MvPolynomial.map_map,h,d.on_base]
  rw [map_zero,MvPolynomial.map_map,h,d.on_lead]

end
end EPI.Incidence.Coble.CenterMeet
