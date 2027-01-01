import EPIPaperIThicknessFamily

/-! At a crossing the product parameters generate the maximal ideal of the total curve. -/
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
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
variable {I J : X.IdealSheafData} {x : X}
open EPI.Incidence.Coble.TwoBranches
open IsLocalRing
open scoped nonZeroDivisors
variable {D O E : X.IdealSheafData}

open EPI.Incidence.Coble.Hypersurface (principal)
variable {p : X ⟶ SpecOf (PowerSeries K)}

theorem maximal_of_quotient {R : Type u} [CommRing R] [IsLocalRing R] {A : Ideal R}
    (e : (R ⧸ A) ≃+* K) : A = maximalIdeal R := by
  let f := e.toRingHom.comp (Ideal.Quotient.mk A)
  have h : Function.Surjective f := e.surjective.comp Ideal.Quotient.mk_surjective
  rw [← ker_eq_maximalIdeal f h]
  ext x
  change x ∈ A ↔ e (Ideal.Quotient.mk A x) = 0
  rw [map_eq_zero_iff _ e.injective,Ideal.Quotient.eq_zero_iff_mem]

theorem Family.generators (c : Family p D O E) (y : D.subscheme)
    (h : D.subschemeι y ∈ ((D ⊔ O) ⊔ (D ⊔ E)).support) :
    axis D O y ⊔ axis D E y = maximalIdeal (D.subscheme.presheaf.stalk y) := by
  have g : D ⊔ (O ⊔ E) = (D ⊔ O) ⊔ (D ⊔ E) := by
    rw [← sup_assoc (D ⊔ O) D E, sup_comm (D ⊔ O) D, sup_left_idem, sup_assoc]
  have v : Pieces (D ⊔ (O ⊔ E)) (SpecOf K) := by
    rw [g]
    exact c.nodes
  rw [← g] at h
  obtain ⟨_,⟨e⟩⟩ := v.rational h
  have w := maximal_of_quotient ((cut_stalk D (O ⊔ E) y).symm.trans e)
  rw [comap_sup,stalkIdeal_sup] at w
  exact w

theorem Family.thickness_one (c : Family p D O E) (y : D.subscheme)
    (h : D.subschemeι y ∈ ((D ⊔ O) ⊔ (D ⊔ E)).support) :
    ∃ a b : D.subscheme.presheaf.stalk y, a*b = time (baseMap D p) y ∧
      Ideal.span {a,b} = maximalIdeal (D.subscheme.presheaf.stalk y) ∧
      a ∈ nonZeroDivisors _ ∧ b ∈ nonZeroDivisors _ ∧
      axis D O y = Ideal.span {a} ∧ axis D E y = Ideal.span {b} := by
  obtain ⟨a,b,w⟩ := c.product y
  exact ⟨a,b,w.equation,w.pair.symm.trans (c.generators y h),w.first,w.second,w.left,w.right⟩

end
end EPI.Incidence.Coble.Thickness
