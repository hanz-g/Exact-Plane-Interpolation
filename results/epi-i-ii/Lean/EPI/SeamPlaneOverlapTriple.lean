import EPI.SeamPlaneOverlapTurn

/-! Identity, inverse and cocycle laws on all intersections of the three plane charts. -/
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

theorem allowed_self (ρ : Plane K →+* A) (i : Patch) : Allowed ρ i i 1 := by
  rw [Allowed,denom,coord_axis,map_one,mul_one]

theorem turn_self (ρ : Plane K →+* A) (i : Patch) : turn ρ i i 1 = ρ := by
  apply MvPolynomial.ringHom_ext (turn_C ρ i i 1)
  intro r
  rw [turn_X,coord_free,one_mul]

theorem Allowed.unit (p : Allowed ρ i j t) : IsUnit t :=
  IsUnit.of_mul_eq_one _ p

theorem Allowed.trans (p : Allowed ρ i j t) (r : Allowed (turn ρ i j t) j l k) :
    Allowed ρ i l (k*t) := by
  rwa [Allowed,denom,turn_coordinate p,← mul_assoc] at r

theorem turn_comp (p : Allowed ρ i j t) (l : Patch) (k : A) :
    turn (turn ρ i j t) j l k = turn ρ i l (k*t) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [turn_C,turn_C,turn_C]
  intro a
  rw [turn_X,turn_coordinate p,turn_X,mul_assoc]

theorem Allowed.inverse (p : Allowed ρ i j t) :
    Allowed (turn ρ i j t) j i (ρ (denom i j)) := by
  change ρ (denom i j) * turn ρ i j t (coordinate j (axis i)) = 1
  rw [turn_coordinate p,coord_axis,map_one,mul_one,mul_comm]
  exact p

theorem turn_inverse (p : Allowed ρ i j t) :
    turn (turn ρ i j t) j i (ρ (denom i j)) = ρ := by
  rw [turn_comp p,mul_comm,show t*ρ (denom i j) = 1 from p,turn_self]

theorem Allowed.map (p : Allowed ρ i j t) (σ : A →+* B) :
    Allowed (σ.comp ρ) i j (σ t) := by
  rw [Allowed,RingHom.comp_apply,← map_mul,show t*ρ (denom i j) = 1 from p,map_one]

end
end EPI.Incidence.Coble.PlaneOverlap
