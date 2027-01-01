import EPIPaperICommonNormalLocalPair093
import EPIPaperICommonNormalProductTarget093
import EPIActualClosedCutPullbackComparison
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Blowup.TwistingSheaf

/-! Paper I, Section 2. Flatness and polarized fibres of a locally trivial line fibration. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass projectiveLine)
open TauCeti.AlgebraicGeometry.LineBundleClass
open Scheme.IdealSheafData RingTheory.Sequence
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X Y T S : Scheme.{u}}

section
/-! Affine quotient opens of the given centre. -/
open EPI.ActualClosedCutPullbackComparison
variable (g : Y ⟶ X) [IsClosedImmersion g] (U : X.affineOpens)

abbrev chartRing := Γ(X,U.val) ⧸ g.ker.ideal U

abbrev chartQuotient := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (g.ker.ideal U)))

omit [IsClosedImmersion g] in
theorem chart_kernel :
    (chartQuotient g U).ker = g.ker.comap U.property.fromSpec := by
  let A := CommRingCat.of Γ(X,U.val)
  let q := CommRingCat.ofHom (Ideal.Quotient.mk (g.ker.ideal U))
  have hk : RingHom.ker q.hom = g.ker.ideal U := Ideal.mk_ker
  exact (Scheme.Hom.ker_Spec_map q).trans
    ((congrArg (fun L : Ideal A => ofIdealTop (L.map (Scheme.ΓSpecIso A).inv.hom)) hk).trans
      (g.ker.comap_fromSpec_eq_ofIdealTop U.property).symm)

theorem centre_chart {x : Y} (hx : g x ∈ U.val) :
    ∃ c : Spec (.of (chartRing g U)) ⟶ Y, IsOpenImmersion c ∧
      x ∈ Set.range c ∧ chartQuotient g U ≫ U.property.fromSpec = c ≫ g := by
  let _ : IsClosedImmersion (chartQuotient g U) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let c := actualClosedCutToSubscheme U.property.fromSpec g (chartQuotient g U) (chart_kernel g U)
  have h : IsPullback (chartQuotient g U) c U.property.fromSpec g :=
    actual_closed_cut_cartesian _ _ _ (chart_kernel g U)
  refine ⟨c,MorphismProperty.of_isPullback h (IsAffineOpen.isOpenImmersion_fromSpec U.property),
    ?_,h.w⟩
  have y : x ∈ Set.range (pullback.snd U.property.fromSpec g) := by
    rw [Scheme.Pullback.range_snd,U.property.range_fromSpec]
    exact hx
  obtain ⟨a,ha⟩ := y
  exact ⟨h.isoPullback.inv a,by rw [← Scheme.Hom.comp_apply,h.isoPullback_inv_snd,ha]⟩
end

section
/-! Base change of the exceptional line over an arbitrary residue field. -/
variable {p : X ⟶ S} {M : LineBundleClass X}

/-- Local trivialisations retain the relatively ample bundle as well
as the actual projection. The open in the base may be any affine. -/
def HasPolarChart (q : X ⟶ S) (L : LineBundleClass X) (x : S) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (c : Spec (.of R) ⟶ S),
    IsOpenImmersion c ∧ x ∈ Set.range c ∧
      ∃ a : projectiveLine R ⟶ X,
        IsPullback a (projectiveLine R ↘ Spec (.of R)) q c ∧
        LineBundleClass.pullback a L = projectiveLine.twistingSheafClass R 1

theorem HasPolarChart.polar {x : S} (h : HasPolarChart p M x) :
    PolarLine p M (S.fromSpecResidueField x) := by
  obtain ⟨R,r,c,hc,hx,a,s,t⟩ := h
  have d : Set.range (S.fromSpecResidueField x) ⊆ Set.range c := by
    rintro _ ⟨y,rfl⟩
    rwa [Scheme.fromSpecResidueField_apply]
  let u := IsOpenImmersion.lift c (S.fromSpecResidueField x) d
  have e : u ≫ c = S.fromSpecResidueField x := IsOpenImmersion.lift_fac _ _ _
  rw [← e]
  refine PolarLine.descend ?_ s
  rw [t]
  exact polar_standard u
end

section
/-! Flatness from local trivialisations on the source. -/
variable {p : X ⟶ S} {M : LineBundleClass X}

theorem HasPolarChart.flat_near (x : X) (h : HasPolarChart p M (p x)) :
    ∃ U : X.Opens, x ∈ U ∧ Flat (U.ι ≫ p) := by
  obtain ⟨R,r,c,hc,hx,a,s,t⟩ := h
  have : IsOpenImmersion a := MorphismProperty.of_isPullback s.flip hc
  refine ⟨a.opensRange,?_,?_⟩
  · have e : x ∈ Set.range (pullback.fst p c) := by
      rw [Scheme.Pullback.range_fst]
      exact hx
    obtain ⟨y,hy⟩ := e
    exact ⟨s.isoPullback.inv y,by rw [← Scheme.Hom.comp_apply,s.isoPullback_inv_fst,hy]⟩
  · rw [← a.isoOpensRange_inv_comp,Category.assoc,s.w]
    infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem flat_of_polar_charts (h : ∀ x : S, HasPolarChart p M x) : Flat p := by
  choose U hx a using fun x : X => HasPolarChart.flat_near x (h (p x))
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P:=@AlgebraicGeometry.Flat.{u}) (f:=p) U ?_ a
  exact top_le_iff.mp fun x _ => (le_iSup U x : U x ≤ iSup U) (hx x)
end

end
end EPI.Incidence.Coble.NormalPencil
