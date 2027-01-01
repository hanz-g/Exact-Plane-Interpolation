import EPI.SeamProjectiveRestrict

/-! Transition units on all overlaps between two of the three plane charts. -/
namespace EPI.Incidence.Coble.ProjectiveRows
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

open MvPolynomial

variable {D' : Expansion K 11} {E' : Expansion K 1} {m n : ℕ} {H : Expansion K m}
variable {ρ ξ : Bin K →+* A} {x' y' : K} {α β u t a b k : A}

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal
variable {i j : Patch} {w : Fin 2 → PowerSeries K} {i₀ : Fin 2} {γ : Plane K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable [CharZero K]

theorem plane (l : Front V i j) (p : Allowed (closed ρ) i j t)
    (h : Active e (swift V i) (gentle V i) x y ρ)
    (r : Active e (swift V j) (gentle V j) x' y' (restrictBase (turn (closed ρ) i j t))) :
    Change e (swift V i) (gentle V i) x y ρ (swift V j) (gentle V j) x' y'
      (restrictBase (turn (closed ρ) i j t)) (t^6) (PlaneOverlap.shear V (closed ρ) i j t) := by
  have a := closed_restrict (φ:=turn (closed ρ) i j t)
    (by rw [turn_C,closed_param])
  refine change h r (fun b => ?_) ((IsUnit.of_mul_eq_one _ p).pow 6) ?_
  · rw [a,turn_C]
  rw [a]
  exact l.test p
end
end EPI.Incidence.Coble.ProjectiveRows
