import EPI.SeamSpliceMatching

/-! The difference map onto the intersection is surjective. Its kernel is precisely the image of the two restrictions. -/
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

def difference (I J : Ideal A) : Pieces I J →+ A ⧸ (I ⊔ J) :=
  (left I J).toAddMonoidHom - (right I J).toAddMonoidHom

theorem diff_zero (I J : Ideal A) (y : Pieces I J) : difference I J y = 0 ↔ y ∈ Matching I J :=
  sub_eq_zero

theorem diff_onto (I J : Ideal A) : Function.Surjective (difference I J) := by
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨(Ideal.Quotient.mk I x,Ideal.Quotient.mk J 0),?_⟩
  change Ideal.Quotient.mk (I ⊔ J) x - Ideal.Quotient.mk (I ⊔ J) 0 = _
  rw [map_zero,sub_zero]

def parts (e : B ≃+* Matching I J) : B →+* Pieces I J :=
  (Matching I J).subtype.comp e.toRingHom

theorem parts_injective (e : B ≃+* Matching I J) : Function.Injective (parts e) :=
  fun _ _ h => e.injective (Subtype.ext h)

theorem parts_exact (e : B ≃+* Matching I J) :
    Function.Exact (parts e) (difference I J) := by
  intro y
  rw [diff_zero]
  constructor
  · intro h
    exact ⟨e.symm ⟨y,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  rintro ⟨x,rfl⟩
  exact (e x).property

theorem difference_on (e : B ≃+* Matching I J) (x : B) :
    difference I J (parts e x) = 0 := (parts_exact e).apply_apply_eq_zero x
end
end EPI.Incidence.Coble.Splice
