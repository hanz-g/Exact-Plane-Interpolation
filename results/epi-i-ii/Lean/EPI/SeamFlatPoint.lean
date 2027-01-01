import EPI.SeamFlatAtlas

/-! The principal opens impose no extra condition on any local test at the indicated special points. -/
namespace EPI.Incidence.Coble.SeamFlat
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
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

variable {d₀ : Bin K} {i : Face}

variable {π : A →+* K} {p : Plane K →+* A}

theorem selected (l : ∀ a, π a ≠ 0 → IsUnit a) (w : π.comp p = CenterMeet.residue z)
    (t : MvPolynomial.eval z d₀ ≠ 0) : IsUnit (p (liftPlane d₀)) := by
  apply l
  rw [← RingHom.comp_apply,w,CenterMeet.residue,RingHom.comp_apply,liftPlane_spec]
  exact t

def ExtendsPoint (S : Expansion K m) (d : Bin K) (i : Face) (p : Plane K →+* A) (t : A) :=
  ∃! τ : OpenRing S d i →+* A, τ.comp (descend (space i S) (divisor i S) (denominator d)) =
    Polynomial.eval₂RingHom p t

theorem local_point (S : Expansion K m) (i : Face) (t : A)
    (l : ∀ a, π a ≠ 0 → IsUnit a) (w : π.comp p = CenterMeet.residue z)
    (d : MvPolynomial.eval z d₀ ≠ 0) :
    ExtendsPoint S d₀ i p t ↔ ModelPoint S p (leftCoord i t) (rightCoord i t) := by
  rw [ExtendsPoint,by_coordinates,and_iff_left (selected l w d)]

theorem Together.common {F : Expansion K 11} {E : Expansion K 1} (u : Together F E d₀)
    (r : Both F E z) (i : Face) (t : A)
    (l : ∀ a, π a ≠ 0 → IsUnit a) (w : π.comp p = CenterMeet.residue z) :
    ExtendsPoint F d₀ i p t ∧ ExtendsPoint E d₀ i p t ↔
    ModelPoint F p (leftCoord i t) (rightCoord i t) ∧
      ModelPoint E p (leftCoord i t) (rightCoord i t) := by
  rw [local_point F i t l w (u.covers z r),local_point E i t l w (u.covers z r)]
end
end EPI.Incidence.Coble.SeamFlat
