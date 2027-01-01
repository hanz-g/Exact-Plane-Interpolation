import EPI.SeamPlaneOverlapLocalize

/-! Plane overlap equivalences for arbitrary rings of points, including thicknesses where the smoothing parameter vanishes. -/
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

def lift (p : Allowed ρ i j t) : Doubled K i j →+* A :=
  IsLocalization.Away.lift (denom i j) (IsUnit.of_mul_eq_one_right _ p)

theorem lift_point (p : Allowed ρ i j t) : (lift p).comp (pointMap K i j) = ρ :=
  RingHom.ext fun _ => IsLocalization.Away.lift_eq (denom i j) (IsUnit.of_mul_eq_one_right _ p) _

theorem lift_ratio (p : Allowed ρ i j t) : lift p (ratio K i j) = t := by
  have k := (valid K i j).map (lift p)
  rw [lift_point] at k
  exact (IsUnit.of_mul_eq_one_right _ p).mul_right_cancel (Eq.trans k p.symm)

theorem Front.test (d : Front V i j) (p : Allowed ρ i j t) (x y : A) :
    let z := normal V ρ i j t x y
    (ModelPoint (swift V j) (turn ρ i j t) z y ↔ ModelPoint (swift V i) ρ x y) ∧
    (ModelPoint (gentle V j) (turn ρ i j t) z y ↔ ModelPoint (gentle V i) ρ x y) := by
  have h := And.intro (d.fast.test (lift p) x y) (d.slow.test (lift p) x y)
  simp only [turn_map,lift_point,lift_ratio,map_pow,shear_map] at h
  exact h

theorem Front.normal_base (V : Cover Y s) (p : Allowed ρ i j t) (x y : A) :
    (turn ρ i j t (C PowerSeries.X) * normal V ρ i j t x y -
      turn ρ i j t (swift V j).base * y) =
      t^6*(ρ (C PowerSeries.X)*x - ρ (swift V i).base*y) := by
  rw [turn_C,shear_base V p,normal]
  ring

end
end EPI.Incidence.Coble.PlaneOverlap
