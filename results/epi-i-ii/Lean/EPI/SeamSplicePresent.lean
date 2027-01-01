import EPI.SeamSpliceExact

/-! On the old component the coordinate t disappears, and on the intersection only the two plane equations remain. -/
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

abbrev OldRing (S : Expansion K m) := Hyp (residualRows S 0)
abbrev JointRing (S : Expansion K m) := Bin K ⧸ seamIdeal S
abbrev Join (S : Expansion K m) := Matching (normalPiece S) (oldPiece S)
abbrev Combined (S : Expansion K m) := Pieces (normalPiece S) (oldPiece S)

theorem old_presentation (S : Expansion K m) :
    ∃ e : (Polynomial (Bin K) ⧸ oldPiece S) ≃+* OldRing S,
      ∀ x, e (Ideal.Quotient.mk (oldPiece S) x) =
        hypMap (residualRows S 0) (Polynomial.constantCoeff x) := by
  let v := (hypMap (residualRows S 0)).comp Polynomial.constantCoeff
  have h : Function.Surjective v := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨C x,by dsimp only [v,RingHom.comp_apply];rw [zero_plane]⟩
  have t (x) : Ideal.Quotient.mk (oldPiece S) x = 0 ↔ v x = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem,oldPiece,pair_modulo (ratio_special _),zero_form]
    dsimp only [v,RingHom.comp_apply]
    rw [hypMap,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  obtain ⟨e,p,_⟩ := same_kernel Ideal.Quotient.mk_surjective h t
  exact ⟨e,p⟩

theorem joint_presentation (S : Expansion K m) :
    ∃ e : (Polynomial (Bin K) ⧸ meeting S) ≃+* JointRing S,
      ∀ x, e (Ideal.Quotient.mk (meeting S) x) =
        Ideal.Quotient.mk (seamIdeal S) (Polynomial.constantCoeff x) := by
  let v := (Ideal.Quotient.mk (seamIdeal S)).comp Polynomial.constantCoeff
  have h : Function.Surjective v := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨C x,by dsimp only [v,RingHom.comp_apply];rw [zero_plane]⟩
  have t (x) : Ideal.Quotient.mk (meeting S) x = 0 ↔ v x = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem,component_intersection]
    dsimp only [v,RingHom.comp_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨e,p,_⟩ := same_kernel Ideal.Quotient.mk_surjective h t
  exact ⟨e,p⟩
end
end EPI.Incidence.Coble.Splice
