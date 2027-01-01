import EPI.SeamReconstructClosed

/-! The two residual equations at the seam share no polynomial factor on any actual base chart. -/
namespace EPI.Incidence.Coble.Splice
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
open EPI.Incidence.Coble.Reconstruct
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

variable {I J : Ideal A}
variable {F G D : Bin K} {S T : Expansion K m} {z : Fin 2 → K}

structure Separate (S : Expansion K m) : Prop extends Entire S where
  coprime : IsRelPrime (residualBase S) (residualRows S 0)

theorem separate (p : regular S z) (l : ∀ d, Guard S d → IsUnit d) : Separate S := by
  have h := entire p l
  refine ⟨h,?_⟩
  intro d k r
  exact l d ⟨k,r,fun i => (h.test i).enlarge (one_dvd _)⟩

theorem separate_plane [CharZero K] [IsAlgClosed K] {e : FieldOfDefinition →+* K} {j : Patch}
    (p : ∀ z, ¬ Image.OnMark (point e) (vector z j) → regular S z) : Separate S := by
  obtain ⟨y,h⟩ := off_sample e j
  exact separate (p y h) fun _ g => plane_unit g p

theorem separate_direction [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {p : K × K} {W : Fin 2 → PowerSeries K}
    {i : Fin 2} {β : Plane K}
    (r : PowerSeries.constantCoeff ∘ W = markCoordinate p)
    (t : Transition S T (radial W i) (MvPolynomial.X 0 ^ 2) β (MvPolynomial.X 0 ^ n))
    (a : ∀ z, ¬ Image.OnMark (point e) (vector z .front) → regular S z)
    (b : ∀ z, z 0 = 0 → regular T z) : Separate T :=
  separate (b 0 rfl) fun _ => radial_unit r t a b
end
end EPI.Incidence.Coble.Splice
