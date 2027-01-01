import EPI.SeamProjectiveForms

/-! Individual sections and the whole product agree as homogeneous ideals under every overlap. -/
namespace EPI.Incidence.Coble.ProjectiveRows
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open MvPolynomial Bridge
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {n m : ℕ}
variable {P Q : Matrix2 K} {F G : Bin K} {e : FieldOfDefinition →+* K}
variable {v : Fin (11+1) → K} {f : Fin 11 → K} {c d : K}

variable {U : Matrix2 A} {S T : Bin A} {r : Fin 11 → A}
variable {V W : Matrix2 A} {S' T' : Bin A} {α β k l u w : A} {σ : K →+* A}

theorem section_ideal (p : RelatedRows U V α β k) (c : A) :
    Ideal.map (substitution α β) (Ideal.span {row V c}) = Ideal.span {row U c} := by
  rw [Ideal.map_span,Set.image_singleton,sub_row p,Ideal.span_singleton_mul_left_unit
    (p.scale.map (C (σ:=Fin 2)))]

theorem pole_ideal (p : RelatedRows U V α β k) :
    Ideal.map (substitution α β) (Ideal.span {first V}) = Ideal.span {first U} := by
  rw [Ideal.map_span,Set.image_singleton,sub_first p,Ideal.span_singleton_mul_left_unit
    (p.scale.map (C (σ:=Fin 2)))]

theorem product_ideal (p : RelatedRows U V α β k) (r : Fin 11 → A) :
    Ideal.map (substitution α β) (Ideal.span {∏ i, row V (r i)}) =
      Ideal.span {∏ i, row U (r i)} := by
  rw [Ideal.map_span,Set.image_singleton,map_prod]
  simp only [sub_row p,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  exact Ideal.span_singleton_mul_left_unit ((p.scale.map (C (σ:=Fin 2))).pow 11) _

theorem different_sum {c d : A} (t : IsUnit (c-d)) :
    Ideal.span {row U c,row U d} = Ideal.span {first U,second U} := by
  have h : IsUnit (C (c-d) : Bin A) := t.map _
  obtain ⟨v,z⟩ := isUnit_iff_exists_inv.mp h
  -- The sign is fixed by subtracting the first equation from the second.
  ext p
  simp only [Ideal.mem_span_pair,row]
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨-a*C c-b*C d,a+b,by ring⟩
  rintro ⟨a,b,rfl⟩
  rw [map_sub] at z
  exact ⟨b-(a+b*C c)*v,(a+b*C c)*v,by linear_combination ((a+b*C c)*first U)*z⟩
end
end EPI.Incidence.Coble.ProjectiveRows
