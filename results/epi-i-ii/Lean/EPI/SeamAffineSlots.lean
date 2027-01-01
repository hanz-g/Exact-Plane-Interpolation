import EPI.SeamAffineFinite

/-! The omitted marked points are a finite list even after pulling back to either direction chart away from its exceptional line. -/
namespace EPI.Incidence.Coble.SeamAffine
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
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open MvPolynomial Image
variable {z w : Fin 2 → K} {F G P Q D : Bin K} {S T : Expansion K m}
variable {α : Type*} [Fintype α] {u : α → Fin 2 → K}

variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {p : K × K} {i : Fin 2} {j : Patch}

def slot (j : Patch) (p : K × K) (k : Fin 2) :=
  planePoint p (free j k) / planePoint p (PlaneOverlap.axis j)

theorem recovered (r : Parallel (vector z j) (planePoint p)) : z = slot j p := by
  have d : vector z j (PlaneOverlap.axis j) = 1 := by cases j <;> rfl
  have n : planePoint p (PlaneOverlap.axis j) ≠ 0 := by
    intro t
    have h := r (PlaneOverlap.axis j) 0
    rw [d,one_mul,t,mul_zero] at h
    exact one_ne_zero h
  funext k
  have e : vector z j (free j k) = z k := by cases j <;> fin_cases k <;> rfl
  apply (eq_div_iff n).mpr
  have h := r (free j k) (PlaneOverlap.axis j)
  rwa [e,d,one_mul] at h

theorem marked_slot [CharZero K] (p : OnMark (point e) (vector z j)) :
    ∃ k, z = slot j (site (point e) k) := by
  obtain ⟨k,h⟩ := mark_cover e _ p
  exact ⟨k,recovered h⟩

def directionSlot (p : K × K) (i : Fin 2) (w : Fin 2 → K) :=
  ![w i - markCoordinate p i, (w i.rev - markCoordinate p i.rev) / (w i - markCoordinate p i)]

theorem retrieve (p : K × K) (i : Fin 2) (h : z 0 ≠ 0) :
    z = directionSlot p i (source p i z) := by
  funext k
  fin_cases i <;> fin_cases k <;>
    simp [directionSlot,source,PlaneBlowup.ray,mul_div_cancel_left₀ _ h]
end
end EPI.Incidence.Coble.SeamAffine
