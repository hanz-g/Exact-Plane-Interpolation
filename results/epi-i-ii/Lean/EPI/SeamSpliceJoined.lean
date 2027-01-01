import EPI.SeamSplicePresent

/-! The closed fiber of the actual power-series quotient, with both restriction maps to the component rings and the exact seam quotient. -/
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

theorem Separate.join (p : Separate S) :
    ∃ e : Display S .old ≃+* Join S,
      ∀ x, e (displayMap S .old x) = toMatching (normalPiece S) (oldPiece S) x := by
  have h : Function.Surjective (displayMap S .old) := Ideal.Quotient.mk_surjective
  have t (x) : displayMap S .old x = 0 ↔ toMatching (normalPiece S) (oldPiece S) x = 0 := by
    rw [toMatching_zero,displayMap,SeamFlat.push,Ideal.Quotient.eq_zero_iff_mem,p.intersection]
  obtain ⟨e,r,_⟩ := same_kernel h (glue _ _) t
  exact ⟨e,r⟩

structure Data (S : Expansion K m) where
  joined : ClosedChart S .old ≃+* Join S
  common : (Polynomial (Bin K) ⧸ meeting S) ≃+* JointRing S
  old : (Polynomial (Bin K) ⧸ oldPiece S) ≃+* OldRing S
  joined_map : ∀ x, joined (closedMap S .old x) =
    toMatching (normalPiece S) (oldPiece S) (SeamFlat.residue K x)
  common_map : ∀ x, common (Ideal.Quotient.mk (meeting S) x) =
    Ideal.Quotient.mk (seamIdeal S) (Polynomial.constantCoeff x)
  old_map : ∀ x, old (Ideal.Quotient.mk (oldPiece S) x) =
    hypMap (residualRows S 0) (Polynomial.constantCoeff x)

theorem Separate.data (p : Separate S) : Nonempty (Data S) := by
  obtain ⟨q,w⟩ := closed_presentation S .old
  obtain ⟨e,t⟩ := p.join
  obtain ⟨k,h⟩ := joint_presentation S
  obtain ⟨l,u⟩ := old_presentation S
  refine ⟨⟨q.trans e,k,l,fun x => ?_,h,u⟩⟩
  rw [RingEquiv.trans_apply,w,t]
end
end EPI.Incidence.Coble.Splice
