import EPIPaperICommonApplicationUniqueAuxiliary

/-! The kernel of a section over a domain is already determined by its geometric generic point. This only needs injectivity of the scalar map. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open ActualSecondGeometry
universe u
attribute [local instance 2100] Field.toCommRing
variable {X Y S B : Scheme.{u}}

theorem marked_kernel_generic {R S : Type u} [CommRing R] [CommRing S]
    {φ : R →+* S} (a : Function.Injective φ) (p : Spec (.of R) ⟶ Y) :
    (Spec.map (CommRingCat.ofHom φ) ≫ p).ker = p.ker := by
  have h : (Spec.map (CommRingCat.ofHom φ)).ker = ⊥ := by
    rw [Scheme.Hom.ker_Spec_map,ofIdealTop_eq_bot_iff,CommRingCat.hom_ofHom,
      (RingHom.injective_iff_ker_eq_bot φ).mp a,Ideal.map_bot]
  rw [Scheme.Hom.ker_comp,h,map_bot]

theorem rigid_mark {K : Type u} [Field K] [X.Over (Spec (.of K))]
    [IsSeparated (X ↘ Spec (.of K))]
    (E : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (d : Module.finrank K Γ(E.obj,⊤) = 1)
    {s t : Γ(E.obj,⊤)} (hs : s ≠ 0) (ht : t ≠ 0)
    (p : Branch.RationalSection K (E.zeroIdealSheaf s))
    (q : Branch.RationalSection K (E.zeroIdealSheaf t)) : p.x = q.x := by
  have := q.x.isClosedImmersion_of_comp_eq_id q.base
  exact OldNodes.section_eq p.base q.base
    (p.cut.symm.trans ((SectionCurve.rigid E d hs ht).trans q.cut))

end
end EPI.Incidence.Coble.TwoWeights.Applications
