import EPI.SeamPlaneOverlapNonzero

/-! On every principal chart intersection the integral equations satisfy both Rees comparison tests. -/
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

abbrev Doubled (K : Type*) [Field K] (i j : Patch) :=
  Localization.Away (denom i j : Plane K)

def pointMap (K : Type*) [Field K] (i j : Patch) :=
  algebraMap (Plane K) (Doubled K i j)

theorem invertible (K : Type*) [Field K] (i j : Patch) :
    IsUnit (pointMap K i j (denom i j)) :=
  IsLocalization.Away.algebraMap_isUnit _

def ratio (K : Type*) [Field K] (i j : Patch) : Doubled K i j := ↑(invertible K i j).unit⁻¹

theorem valid (K : Type*) [Field K] (i j : Patch) :
    Allowed (pointMap K i j) i j (ratio K i j) :=
  (invertible K i j).val_inv_mul

structure Front (V : Cover Y s) (i j : Patch) : Prop where
  fast : let ρ := pointMap K i j
         let t := ratio K i j
         Cross (swift V j) (swift V i) (turn ρ i j t) ρ (t^6) (shear V ρ i j t) (t^67)
  slow : let ρ := pointMap K i j
         let t := ratio K i j
         Cross (gentle V j) (gentle V i) (turn ρ i j t) ρ (t^6) (shear V ρ i j t) (t^6)

theorem fronts [CharZero K] [IsAlgClosed K] (V : Cover Y s)
    (a : q.totalDegree ≤ 67) (b : s.totalDegree ≤ 6) (i j : Patch) :
    Front V i j := by
  have l := valid K i j
  have e := plane_sequence V i (denom i j)
  have w := shear_base V l
  refine ⟨⟨turn_C ..,w,shear_fast V a l,e,l.unit.pow _,l.unit.pow _⟩,
    ⟨turn_C ..,?_,shear_slow V b l,?_,l.unit.pow _,l.unit.pow _⟩⟩
  · rw [same_base,same_base]
    exact w
  rw [same_base]
  exact e

end
end EPI.Incidence.Coble.PlaneOverlap
