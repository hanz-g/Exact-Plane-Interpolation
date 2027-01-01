import EPIPaperIBlowupRegular

/-! Compare an affine presentation to a native chart over its original hypersurface, with the base homomorphism fixed. -/
namespace EPI.Incidence.Coble.ModifiedChart
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open Polynomial
variable {K : Type*} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
universe u
variable {A B : Type u} [CommRing A] [CommRing B] {x y : A}

variable {d : A} {u : A →+* B}

theorem native_values {I : Ideal A} (a : pairIdeal x y = I) :
    IsLeftRegular (coeff I x x) ∧ coeff I x x ∣ coeff I x y := by
  refine ⟨native_reg _ _,native_div ?_ ?_⟩ <;> rw [← a,pairIdeal]
  · exact Ideal.subset_span (Set.mem_insert _ _)
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem through_hyp {I : Ideal (Hyp d)} (a : pairIdeal (hypMap d x) (hypMap d y) = I)
    (k : IsLeftRegular (u x)) (w : u x ∣ u y) (h : u d = 0) :
    OverMap ((coeff I (hypMap d x)).comp (hypMap d)) u := by
  obtain ⟨p,r,l⟩ := hypersurface_lift h
  rw [← r] at k w
  obtain ⟨q,g,m⟩ := native_pair (p:=p) a k w
  exact ⟨q,(congrArg (fun j : Hyp d →+* B => j.comp (hypMap d)) g).trans r,
    fun q' t => m q' (l _ t)⟩

theorem on_hyp {I : Ideal (Hyp d)} (a : pairIdeal (hypMap d x) (hypMap d y) = I) :
    let v := (coeff I (hypMap d x)).comp (hypMap d)
    IsLeftRegular (v x) ∧ v x ∣ v y ∧ v d = 0 := by
  obtain ⟨h,g⟩ := native_values a
  refine ⟨h,g,?_⟩
  have t : hypMap d d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  rw [RingHom.comp_apply,t,map_zero]

theorem comparison {I : Ideal (Hyp d)} (a : pairIdeal (hypMap d x) (hypMap d y) = I)
    (c : IsLeftRegular (u x) ∧ u x ∣ u y ∧ u d = 0)
    (v : ∀ (R : Type u) [CommRing R] (p : A →+* R),
      IsLeftRegular (p x) → p x ∣ p y → p d = 0 → OverMap u p) :
    ∃ E : B ≃+* Native I (hypMap d x), ∀ b, E (u b) = coeff I (hypMap d x) (hypMap d b) := by
  obtain ⟨l,r,h⟩ := on_hyp a
  obtain ⟨E,k,_⟩ := by_universal_property u _ (v _ u c.1 c.2.1 c.2.2)
    (through_hyp a l r h) (v _ _ l r h) (through_hyp a c.1 c.2.1 c.2.2)
  exact ⟨E,k⟩

end
end EPI.Incidence.Coble.ModifiedChart
