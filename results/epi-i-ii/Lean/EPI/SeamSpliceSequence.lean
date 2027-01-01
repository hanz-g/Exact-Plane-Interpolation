import EPI.SeamSpliceJoined

/-! The actual restriction and difference sequence as additive groups, with both formulas on representatives. -/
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

open Polynomial

def Data.restrictions (d : Data S) : ClosedChart S .old →+* Combined S := parts d.joined

def Data.boundary (d : Data S) : Combined S →+ JointRing S :=
  d.common.toAddMonoidHom.comp (difference (normalPiece S) (oldPiece S))

theorem Data.restrict_formula (d : Data S) (x : Ambient K) :
    d.restrictions (closedMap S .old x) =
      (Ideal.Quotient.mk (normalPiece S) (SeamFlat.residue K x),
       Ideal.Quotient.mk (oldPiece S) (SeamFlat.residue K x)) :=
  congrArg Subtype.val (d.joined_map x)

theorem Data.boundary_formula (d : Data S) (x y : Polynomial (Bin K)) :
    d.boundary (Ideal.Quotient.mk (normalPiece S) x,Ideal.Quotient.mk (oldPiece S) y) =
      Ideal.Quotient.mk (seamIdeal S) (Polynomial.constantCoeff (x-y)) := by
  change d.common (Ideal.Quotient.mk (meeting S) x - Ideal.Quotient.mk (meeting S) y) = _
  rw [← map_sub,d.common_map]

theorem Data.sequence (d : Data S) :
    Function.Injective d.restrictions ∧
      Function.Exact d.restrictions d.boundary ∧ Function.Surjective d.boundary := by
  refine ⟨parts_injective d.joined,?_,?_⟩
  · intro y
    change d.common (difference _ _ y) = 0 ↔ y ∈ Set.range (parts d.joined)
    exact (map_eq_zero_iff d.common d.common.injective).trans (parts_exact d.joined y)
  intro y
  obtain ⟨a,rfl⟩ := d.common.surjective y
  obtain ⟨b,rfl⟩ := diff_onto (normalPiece S) (oldPiece S) a
  exact ⟨b,rfl⟩
end
end EPI.Incidence.Coble.Splice
