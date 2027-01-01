import EPIPaperITwoStalkAtNode

/-! Over a local ring a product giving a regular parameter has each factor principal. -/
namespace EPI.Incidence.Coble.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
open EPI.Incidence.Coble.TwoBranches
open IsLocalRing
variable {R S : Type u} [CommRing R] [CommRing S]
variable {A B : Ideal R} {t : R}
open scoped nonZeroDivisors

theorem factor [IsLocalRing R] (d : A * B = Ideal.span {t}) (ht : t ∈ R⁰) :
    ∃ a ∈ A, ∃ b ∈ B, a*b = t := by
  obtain ⟨a,ha,b,hb,z,e,u⟩ :
      ∃ a ∈ A, ∃ b ∈ B, ∃ z, a*b = t*z ∧ IsUnit z := by
    by_contra h
    have le : A * B ≤ Ideal.span {t} * maximalIdeal R := by
      apply Ideal.mul_le.mpr
      intro a ha b hb
      have g : a*b ∈ Ideal.span {t} := d.le (Ideal.mul_mem_mul ha hb)
      obtain ⟨z,e⟩ := Ideal.mem_span_singleton.mp g
      refine Ideal.mem_span_singleton_mul.mpr ⟨z,?_,e.symm⟩
      by_contra v
      exact h ⟨a,ha,b,hb,z,e,notMem_maximalIdeal.mp v⟩
    rw [d] at le
    obtain ⟨z,hz,e⟩ := Ideal.mem_span_singleton_mul.mp (le (Ideal.subset_span (Set.mem_singleton t)))
    have ez := (mul_cancel_left_mem_nonZeroDivisors ht).mp (e.trans (mul_one t).symm)
    exact notMem_maximalIdeal.mpr (ez.symm ▸ isUnit_one) hz
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp u
  refine ⟨a,ha,b*w,Ideal.mul_mem_right _ _ hb,?_⟩
  rw [← mul_assoc,e,mul_assoc,hw,mul_one]

theorem generated {a b : R} (ha : a ∈ A) (hb : b ∈ B) (h : b ∈ R⁰)
    (e : A * B = Ideal.span {a*b}) : A = Ideal.span {a} := by
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (e.le (Ideal.mul_mem_mul hx hb))
  refine Ideal.mem_span_singleton.mpr ⟨c,(mul_cancel_right_mem_nonZeroDivisors h).mp ?_⟩
  rw [hc,mul_right_comm a b c]

end
end EPI.Incidence.Coble.Thickness
