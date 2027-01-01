import EPI.SeamFlatTogether

/-! Universal property of the localized two-equation algebra on arbitrary test rings. -/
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

def descend (f g d : A) : A →+* Region f g d :=
  (algebraMap (SliceRing f g) (Region f g d)).comp (push f g)

theorem descend_kills (f g d : A) :
    descend f g d f = 0 ∧ descend f g d g = 0 ∧ IsUnit (descend f g d d) := by
  have k (x) (p : x ∈ pairIdeal f g) : descend f g d x = 0 := by
    have h : push f g x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr p
    rw [descend,RingHom.comp_apply,h,map_zero]
  exact ⟨k _ (Ideal.subset_span (Set.mem_insert _ _)),
    k _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))),
    IsLocalization.Away.algebraMap_isUnit (S:=Region f g d) (push f g d)⟩

theorem descend_ext {u v : Region f g d →+* B}
    (p : u.comp (descend f g d) = v.comp (descend f g d)) : u = v := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (push f g d))
  apply Ideal.Quotient.ringHom_ext
  exact p

theorem descend_unique (a : σ f = 0) (b : σ g = 0) (u : IsUnit (σ d)) :
    ∃! τ : Region f g d →+* B, τ.comp (descend f g d) = σ := by
  have k : ∀ x ∈ pairIdeal f g, σ x = 0 := by
    intro x m
    obtain ⟨y,z,rfl⟩ := Ideal.mem_span_pair.mp m
    rw [map_add,map_mul,map_mul,a,b,mul_zero,mul_zero,add_zero]
  let p : SliceRing f g →+* B := Ideal.Quotient.lift _ σ k
  have t : IsUnit (p (push f g d)) := u
  let τ : Region f g d →+* B := IsLocalization.Away.lift _ t
  have q : τ.comp (descend f g d) = σ := RingHom.ext fun x =>
    IsLocalization.Away.lift_eq (push f g d) t (push f g x)
  exact ⟨τ,q,fun _ r => descend_ext (r.trans q.symm)⟩
end
end EPI.Incidence.Coble.SeamFlat
