import EPI.SeamStrictCurveResult

/-! The relative Cartier condition may be checked on open charts and quotient presentations. -/
namespace EPI.Incidence.Coble.RelativeCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
variable {X Y Z S : Scheme.{u}}
theorem by_charts (I : X.IdealSheafData) (f : X ⟶ S)
    (h : ∀ x : X, ∃ (W : Scheme.{u}) (g : W ⟶ X) (_ : IsOpenImmersion g),
      x ∈ Set.range g ∧ (I.comap g).IsRelativeEffectiveCartier (g ≫ f)) :
    I.IsRelativeEffectiveCartier f := by
  constructor
  · apply isEffectiveCartier_of_forall_exists_isOpenImmersion
    intro x
    obtain ⟨W,g,t,v,r⟩ := h x
    exact ⟨W,g,t,v,r.isEffectiveCartier⟩
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  apply RadialChart.by_points (p:=@Flat)
  intro y
  obtain ⟨W,g,t,v,r⟩ := h (I.subschemeι y)
  let m := (I.comap g).subschemeι
  have e : I.subschemeι.ker.comap g = m.ker := by rw [ker_subschemeι];exact (ker_subschemeι _).symm
  refine ⟨_,overlay m g I.subschemeι e,overlay_open ..,?_,?_⟩
  · rw [overlay_range]
    exact v
  rw [← Category.assoc,overlay_fac,Category.assoc]
  exact r.flat

theorem via_quotient (I : X.IdealSheafData) (m : Y ⟶ X) [IsClosedImmersion m]
    (q : I = m.ker) (f : X ⟶ S) (t : Flat (m ≫ f)) : Flat (I.subschemeι ≫ f) := by
  have e : I.subschemeι.ker.comap (𝟙 X) = m.ker := by rw [ker_subschemeι,comap_id,q]
  let v := overlay m (𝟙 X) I.subschemeι e
  have : IsIso v := (overlay_square m (𝟙 X) I.subschemeι e).isIso_snd_of_isIso
  have w : v ≫ I.subschemeι = m := (overlay_fac m (𝟙 X) I.subschemeι e).trans (Category.comp_id _)
  have a : I.subschemeι = inv v ≫ m := by rw [← w,IsIso.inv_hom_id_assoc]
  rw [a,Category.assoc]
  infer_instance

end
end EPI.Incidence.Coble.RelativeCurve
