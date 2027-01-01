import EPI.SeamPlaneOverlapTriple

/-! Identify the three actual plane patches as dehomogenizations on the two fibers. -/
namespace EPI.Incidence.Coble.PlaneOverlap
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
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {ρ : Plane K →+* A} {k t : A} {S T : Expansion K m}

variable {i j l : Patch} {d : ℕ}

def swift (V : Cover Y s) : Patch → Expansion K 11
  | .front => V.more.affineFast
  | .middle => V.more.middleFast
  | .last => Y.line

def gentle (V : Cover Y s) : Patch → Expansion K 1
  | .front => V.more.affineSlow
  | .middle => V.more.middleSlow
  | .last => V.slow.line

theorem front (F : H 3 K) : dehom K .front F = affine F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [dehom_C];simp [affine]
  | add F G r s => rw [map_add,r,s,map_add]
  | mul_X F j r =>
    rw [map_mul,r,map_mul,dehom_X]
    fin_cases j <;> simp [affine,coordinate,vector]

theorem last (F : H 3 K) : dehom K .last F = lastPlane K F := rfl

theorem center (F : H 3 K) : dehom K .middle F = LocalDisk.middle K F := rfl

theorem same_base (V : Cover Y s) (i : Patch) : (gentle V i).base = (swift V i).base := by
  cases i
  · exact V.more.mainSlow.base
  · exact V.more.thirdSlow.base
  exact V.slow.line_eq.base

theorem base_eq (V : Cover Y s) (i : Patch) :
    residualBase (swift V i) = dehom K i V.equation := by
  cases i
  · rw [front]
    exact V.more.main.1
  · exact V.more.third.1
  exact V.centers.plane_base

theorem generic_fast (V : Cover Y s) (a : q.totalDegree ≤ 67) (i : Patch) :
    genericOf (swift V i) = dehom _ i (ValuedArc.form 67 q) := by
  cases i
  · rw [front,affine_form a]
    exact V.more.main.2.2
  · exact V.more.third.2.2
  exact Y.at_line.equation

theorem generic_slow (V : Cover Y s) (a : s.totalDegree ≤ 6) (i : Patch) :
    genericOf (gentle V i) = dehom _ i (ValuedArc.form 6 s) := by
  cases i
  · rw [front,affine_form a]
    exact V.more.mainSlow.member
  · exact V.more.thirdSlow.member
  exact V.slow.line_eq.member

end
end EPI.Incidence.Coble.PlaneOverlap
