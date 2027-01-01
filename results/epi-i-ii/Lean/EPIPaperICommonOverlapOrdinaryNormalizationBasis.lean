import EPIPaperICommonOverlapNormalizationOrders

/-! I, §7.5. Descend the specified ordinary frame under the isomorphism of punctured curves, retaining all four orders. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}
variable {P : X.Modules}

section
/-! I, §7.5. Sections descend on every subopen of the isomorphism locus of a morphism. -/
variable {Y : Scheme.{u}} (p : Y ⟶ X) [IsIso (p ∣_ U)]

/-- Cancel the open inclusion of the inverse image. No global flatness
or injectivity of the normalization is required. -/
theorem on_iso_sections (M : X.Modules) (a : W ≤ U) :
    Function.Bijective (p.pullbackSections M W) := by
  let q := (p ⁻¹ᵁ U).ι
  have e : q ≫ p = (p ∣_ U) ≫ U.ι := (morphismRestrict_ι p U).symm
  have : IsOpenImmersion (q ≫ p) := by rw [e];infer_instance
  have h : W ≤ (q ≫ p).opensRange := by
    have w : (q ≫ p).opensRange = U := by
      exact (congrArg (fun f : (p ⁻¹ᵁ U).toScheme ⟶ X => Set.range f) e).trans
        (congrArg (fun s : X.Opens => (s : Set X))
          ((Scheme.Hom.opensRange_comp_of_isIso (p ∣_ U) U.ι).trans U.opensRange_ι))
          |> TopologicalSpace.Opens.ext
    exact a.trans w.ge
  have v : p ⁻¹ᵁ W ≤ q.opensRange :=
    (p.preimage_mono a).trans (p ⁻¹ᵁ U).opensRange_ι.ge
  have t := q.bijective_pullbackSections_of_le_opensRange ((pullback p).obj M) _ v
  apply (t.of_comp_iff' _).mp
  have d := (q ≫ p).bijective_pullbackSections_of_le_opensRange M W h
  let i := (sectionsFunctor ((q ≫ p) ⁻¹ᵁ W)).mapIso ((pullbackComp q p).app M).symm
  have w : (q.pullbackSections ((pullback p).obj M) (p ⁻¹ᵁ W)) ∘ p.pullbackSections M W =
      i.hom ∘ (q ≫ p).pullbackSections M W := funext fun s =>
    (p.pullbackSections_comp M W q s).symm
  rw [w]
  exact (ConcreteCategory.bijective_of_isIso i.hom).comp d
end

section
/-! I, §7.5. A specified generator on the ordinary normalization descends as a generator. -/
variable {Y : Scheme.{u}} (p : Y ⟶ X) [IsIso (p ∣_ U)]

theorem frame_descends (n : LineFrame ((pullback p).obj M) (p ⁻¹ᵁ U)) :
    ∃ m : LineFrame M U, m.onPreimage p = n := by
  obtain ⟨x,h⟩ := (on_iso_sections p M (le_refl U)).surjective n.section₀
  refine ⟨⟨x,?_⟩,line_eq h⟩
  intro W j
  let l := (TopologicalSpace.Opens.map p.base).map j
  have a := LineCover.functions_on_iso p j.le
  have b := on_iso_sections p M j.le
  apply (b.of_comp_iff' _).mp
  have w : p.pullbackSections M W ∘ (fun r : Γ(X,W) => r • shrink M j x) =
      (fun r : Γ(Y,p ⁻¹ᵁ W) => r • shrink ((pullback p).obj M) l n.section₀) ∘ p.app W := by
    funext r
    refine Eq.trans ((p.pullbackSections M W).map_smulₛₗ r (shrink M j x)) ?_
    exact congrArg (p.app W r • ·) ((p.pullbackSections_restrict M U j x).symm.trans
      (congrArg (shrink ((pullback p).obj M) l) h))
  erw [w]
  exact (n.frame _ l).comp a
end

section
/-! I, §7.5. Return the actual special-fibre generator for the line on the total family, with all four orders. -/
open IsLocalRing Coordinate Completion
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] {Z : Scheme.{u}} {ρ : X ⟶ Spec (.of K)}
    {p : Spec (.of K) ⟶ X} {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
    (A : Reciprocal D)
open Scheme.Modules
variable {Y : Scheme.{u}} {i : Z ⟶ Y}

theorem special_frame [IsSeparated ρ] (L : InvertibleSheaf Z)
    (c : ∀ j, (D.q j).ker.IsEffectiveCartier) {d : Fin 4 → ℤ}
    (h : LineBundleClass.pullback D.ν (LineBundleClass.mk L) =
      correction (fun j => LineBundleClass.mk (withPole (c j))) d) :
    ∃ m : LineFrame L.obj D.O, ∀ j,
      ArcOrder (arcs A j) (m.onPreimage D.ν) (d j) := by
  have := D.iso
  rw [LineBundleClass.pullback_mk] at h
  obtain ⟨n,w⟩ := normalization_frame A _ c h
  obtain ⟨m,r⟩ := frame_descends (M:=L.obj) D.ν n
  exact ⟨m,r.symm ▸ w⟩

theorem ordinary_frame [IsSeparated ρ] (L : InvertibleSheaf Y)
    (c : ∀ j, (D.q j).ker.IsEffectiveCartier) {d : Fin 4 → ℤ}
    (h : LineBundleClass.pullback D.ν (LineBundleClass.pullback i (LineBundleClass.mk L)) =
      correction (fun j => LineBundleClass.mk (withPole (c j))) d) :
    ∃ v : OnFibre i L.obj D.O, ∀ j,
      ArcOrder (arcs A j) (v.gen₀.onPreimage D.ν) (d j) := by
  rw [LineBundleClass.pullback_mk i] at h
  obtain ⟨m,w⟩ := special_frame A _ c h
  refine ⟨⟨?_,m⟩,w⟩
  intro z _
  obtain ⟨V,k,e⟩ := line_around L (i z)
  exact ⟨V,k,e⟩
end

end
end EPI.FastChain.Overlap
