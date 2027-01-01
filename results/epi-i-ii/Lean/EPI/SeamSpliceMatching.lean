import EPI.SeamSpliceComponents

/-! Functions on a closed union are the fiber product over the scheme-theoretic intersection. No comaximality is assumed. -/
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

abbrev Pieces (I J : Ideal A) := (A ⧸ I) × (A ⧸ J)

def left (I J : Ideal A) : Pieces I J →+* A ⧸ (I ⊔ J) :=
  (Ideal.Quotient.factor (show I ≤ I ⊔ J from le_sup_left)).comp (RingHom.fst _ _)

def right (I J : Ideal A) : Pieces I J →+* A ⧸ (I ⊔ J) :=
  (Ideal.Quotient.factor (show J ≤ I ⊔ J from le_sup_right)).comp (RingHom.snd _ _)

def Matching (I J : Ideal A) : Subring (Pieces I J) :=
  (left I J).eqLocus (right I J)

def diagonal (I J : Ideal A) : A →+* Pieces I J :=
  (Ideal.Quotient.mk I).prod (Ideal.Quotient.mk J)

def toMatching (I J : Ideal A) : A →+* Matching I J :=
  (diagonal I J).codRestrict (Matching I J) fun _ => rfl

theorem agrees (I J : Ideal A) (x y : A) :
    (Ideal.Quotient.mk I x,Ideal.Quotient.mk J y) ∈ Matching I J ↔ x-y ∈ I ⊔ J :=
  Ideal.Quotient.eq

theorem glue (I J : Ideal A) : Function.Surjective (toMatching I J) := by
  rintro ⟨⟨a,b⟩,w⟩
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨u,h,v,k,e⟩ := Submodule.mem_sup.mp ((agrees I J _ _).mp w)
  refine ⟨x-u,Subtype.ext (Prod.ext ?_ ?_)⟩
  · apply Ideal.Quotient.eq.mpr
    rwa [show x-u-x = -u by abel,neg_mem_iff]
  apply Ideal.Quotient.eq.mpr
  rwa [show x-u-y = v by linear_combination -e]

theorem toMatching_zero (I J : Ideal A) (x : A) :
    toMatching I J x = 0 ↔ x ∈ I ⊓ J := by
  rw [← Subtype.val_inj]
  change diagonal I J x = 0 ↔ _
  rw [Prod.ext_iff,Ideal.mem_inf]
  exact and_congr Ideal.Quotient.eq_zero_iff_mem Ideal.Quotient.eq_zero_iff_mem
end
end EPI.Incidence.Coble.Splice
