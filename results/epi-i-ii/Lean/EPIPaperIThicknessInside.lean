import EPIPaperIThicknessRegularLift

/-! Pass from the branch in the ambient space to its local ideal on the total curve. -/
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

def cut_stalk (D I : X.IdealSheafData) (y : D.subscheme) :
    Stalk (D ⊔ I) (D.subschemeι y) ≃+* Stalk (I.comap D.subschemeι) y := by
  let f := (D.subschemeι.stalkMap y).hom
  let J := (I.comap D.subschemeι).stalkIdeal y
  let g := (Ideal.Quotient.mk J).comp f
  have hf : Function.Surjective f := D.subschemeι.stalkMap_surjective y
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hf
  have e : (D ⊔ I).stalkIdeal (D.subschemeι y) = g.ker := by
    have m : g.ker = Ideal.comap f J := by
      ext z
      rw [RingHom.mem_ker, Ideal.mem_comap]
      exact Ideal.Quotient.eq_zero_iff_mem
    have c : Ideal.comap f ⊥ = D.stalkIdeal (D.subschemeι y) := by
      change f.ker = _
      rw [show f.ker = _ from D.subschemeι.ker_stalkMap_of_isClosedImmersion y,
        ker_subschemeι]
    rw [m,stalkIdeal_sup]
    unfold J
    rw [stalkIdeal_comap,Ideal.comap_map_of_surjective f hf,c,sup_comm]
  exact (Ideal.quotEquivOfEq e).trans (RingHom.quotientKerEquivOfSurjective hg)

theorem on_cut (D I : X.IdealSheafData) (y : D.subscheme)
    (h : (I.comap D.subschemeι).stalkIdeal y ≠ ⊤) :
    D.subschemeι y ∈ (D ⊔ I).support := by
  rw [support_sup]
  refine ⟨D.range_subschemeι.le (Set.mem_range_self y),?_⟩
  rw [← mem_support_iff_stalkIdeal_ne_top, support_comap] at h
  exact h

theorem line_on_cut (w : Pieces (D ⊔ I) (Line K)) (y : D.subscheme)
    (h : (I.comap D.subschemeι).stalkIdeal y ≠ ⊤) :
    LinearStalk K (Stalk (I.comap D.subschemeι) y) := by
  obtain ⟨z,_,⟨f⟩⟩ := w.stalk (on_cut D I y h)
  exact ⟨z,⟨(cut_stalk D I y).symm.trans f⟩⟩

end
end EPI.Incidence.Coble.Thickness
