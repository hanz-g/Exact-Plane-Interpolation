import EPI.SeamAffineFamily

/-! Ring-valued points of the entire quotient are exactly the original normalized Rees chart equations. -/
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

theorem section_eq (S : Expansion K m) (i : Face) (x : Ambient K) :
    sectionMap S i x = 0 ↔ x ∈ strictIdeal S i := Ideal.Quotient.eq_zero_iff_mem

theorem kills (S : Expansion K m) (i : Face) :
    sectionMap S i (space i S) = 0 ∧ sectionMap S i (divisor i S) = 0 :=
  ⟨(section_eq ..).mpr (Ideal.subset_span (Set.mem_insert _ _)),
    (section_eq ..).mpr (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩

theorem descent {ρ : Ambient K →+* A} (i : Face) (S : Expansion K m) :
    (∃! τ : Curve S i →+* A, τ.comp (sectionMap S i) = ρ) ↔
      ρ (space i S) = 0 ∧ ρ (divisor i S) = 0 := by
  constructor
  · rintro ⟨τ,rfl,_⟩
    simp only [RingHom.comp_apply,(kills S i).1,(kills S i).2,map_zero,and_self]
  rintro ⟨b,c⟩
  have r : ∀ y ∈ strictIdeal S i, ρ y = 0 := by
    intro y l
    obtain ⟨a,d,rfl⟩ := Ideal.mem_span_pair.mp l
    rw [map_add,map_mul,map_mul,b,c,mul_zero,mul_zero,add_zero]
  let τ : Curve S i →+* A := Ideal.Quotient.lift _ ρ r
  have v : τ.comp (sectionMap S i) = ρ := RingHom.ext fun _ => rfl
  exact ⟨τ,v,fun _ h => Ideal.Quotient.ringHom_ext (h.trans v.symm)⟩

theorem represents (ρ : Ambient K →+* A) (S : Expansion K m) (i : Face) :
    (∃! τ : Curve S i →+* A, τ.comp (sectionMap S i) = ρ) ↔
      ModelPoint S (baseMap ρ) (leftCoord i (ρ Polynomial.X)) (rightCoord i (ρ Polynomial.X)) := by
  have w := represents_face S 1 i ρ
  rw [SeamFlat.represent] at w
  have h : liftPlane (1 : Bin K) = 1 := map_one _
  rw [SeamFlat.denominator,h,map_one,map_one,and_iff_left isUnit_one,map_one,and_iff_left isUnit_one] at w
  exact (descent i S).trans w
end
end EPI.Incidence.Coble.SeamAffine
