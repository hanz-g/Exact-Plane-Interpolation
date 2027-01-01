import EPIPaperICommonLineCoverAdditionalLine

/-! I, §8.1. Identify the line of a horizontal section with the geometric generic point twist. Compute its normalized special cut through the isomorphism locus. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti TauCeti.AlgebraicGeometry EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
open scoped AlgebraicGeometry TensorProduct
universe u
variable {X Y Z : Scheme.{u}} {U : X.Opens}
    {g : Y ⟶ X} {p : Z ⟶ Y} {I : X.IdealSheafData} {J : Z.IdealSheafData}
open EPI.Incidence.Coble.TwoWeights.Lift (outside_ideal)
open Scheme.IdealSheafData

section
/-! I, §8.1. A Cartier section on the total curve supplies the additional line on both end fibres, without any Cartier requirement on the intermediate inverse image. -/
theorem withPole_opposite (d : I.IsEffectiveCartier) :
    LineBundleClass.mk (withPole d) = (LineBundleClass.mk d.toInvertibleSheaf)⁻¹ := rfl

theorem pole_composite (p : Z ⟶ Y) (g : Y ⟶ X) (d : I.IsEffectiveCartier)
    (v : J.IsEffectiveCartier) (k : I.comap (p ≫ g) = J) :
    Nonempty ((lineOn p (lineOn g (withPole d))).obj ≅ (withPole v).obj) := by
  subst J
  apply LineBundleClass.mk_eq_mk_iff.mp
  unfold lineOn
  rw [← LineBundleClass.pullback_mk,← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp,withPole_opposite,LineBundleClass.pullback_inv,
    d.pullback_mk_toInvertibleSheaf v, withPole_opposite]

theorem pole_away (d : I.IsEffectiveCartier) (h : U ≤ I.support.compl) :
    Nonempty (LineFrame (withPole d).obj U) := by
  obtain ⟨e,_⟩ := pole_dual_frame d (outside_ideal h)
  exact ⟨e⟩
end

section
/-! Pull one horizontal section through both generic base changes and identify its dual ideal with the required single pole. -/
variable {A B : Scheme.{u}} {a : X ⟶ A} {b : Y ⟶ B} {c : B ⟶ A}
    {K : Type u} [Field K] [Z.Over (Spec (.of K))]
    {l : Spec (.of K) ⟶ B} [IsSeparated a]
    (G : IsPullback g b a c) (H : IsPullback p (Z ↘ Spec (.of K)) b l)
    [IsSeparated (Z ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (Z ↘ Spec (.of K))]
include G H

theorem geometric_pole (σ : A ⟶ X) (s : σ ≫ a = 𝟙 _) (d : σ.ker.IsEffectiveCartier) :
    ∃ (q : Spec (.of K) ⟶ Z) (v : q.ker.IsEffectiveCartier),
      q ≫ (Z ↘ Spec (.of K)) = 𝟙 _ ∧ q ≫ p ≫ g = (l ≫ c) ≫ σ ∧
      q.ker = (σ.ker.comap g).comap p ∧
      Nonempty ((lineOn p (lineOn g (withPole d))).obj ≅ (withPole v).obj) := by
  obtain ⟨q,t,r,k⟩ := pullback_mark (p ≫ g) (H.paste_horiz G) σ s
  have v := rational_cartier (K:=K) (I:=q.ker) ⟨q,t,rfl⟩
  exact ⟨q,v,t,r,k.trans (comap_comp _ _ _),pole_composite p g d v k.symm⟩
end

section
/-! A point in the isomorphism locus of the normalization has the indicated scheme-theoretic fibre, without flatness of the global normalization. -/
variable {S : Scheme.{u}}

theorem lift_over_iso (p : Z ⟶ Y) (V : Y.Opens) [IsIso (p ∣_ V)]
    (q : S ⟶ Z) (h : ⊤ ≤ (q ≫ p) ⁻¹ᵁ V) : IsPullback q (𝟙 S) p (q ≫ p) := by
  let y : S ⟶ V := IsOpenImmersion.lift V.ι (q ≫ p) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact h (Set.mem_univ x))
  have a : y ≫ V.ι = q ≫ p := IsOpenImmersion.lift_fac _ _ _
  have k := isPullback_morphismRestrict p V
  let t := k.lift y q a
  have t₁ : t ≫ (p ∣_ V) = y := k.lift_fst _ _ _
  have t₂ : t ≫ (p ⁻¹ᵁ V).ι = q := k.lift_snd _ _ _
  have e : IsPullback t (𝟙 S) (p ∣_ V) y := .of_vert_isIso ⟨by rw [t₁, Category.id_comp]⟩
  have b := e.paste_horiz k.flip
  rw [t₂,a] at b
  exact b

theorem cut_over_iso (p : Z ⟶ Y) (V : Y.Opens) [IsIso (p ∣_ V)]
    (q : S ⟶ Z) [IsClosedImmersion (q ≫ p)] (h : ⊤ ≤ (q ≫ p) ⁻¹ᵁ V) :
    q.ker = (q ≫ p).ker.comap p :=
  ker_eq_comap_of_isPullback _ (lift_over_iso p V q h)
end

section
/-! A specified point over a section on the closed fibre cuts out the pullback of its total ideal. Then pull back once more through the isomorphism locus. -/
variable {A D : Scheme.{u}} {a : X ⟶ A} {b : Y ⟶ D} {c : D ⟶ A}
    [IsSeparated a] (H : IsPullback g b a c)
include H

theorem section_cut (σ : A ⟶ X) (s : σ ≫ a = 𝟙 _)
    (r : D ⟶ Y) (hr : r ≫ b = 𝟙 _) (w : r ≫ g = c ≫ σ) :
    r.ker = σ.ker.comap g := by
  obtain ⟨t,ht,wt,u⟩ := pullback_mark g H σ s
  have e : r = t := H.hom_ext (w.trans wt.symm) (hr.trans ht.symm)
  rw [e,u]

theorem normalized_cut (σ : A ⟶ X) (s : σ ≫ a = 𝟙 _)
    (V : Y.Opens) [IsIso (p ∣_ V)] (q : D ⟶ Z) (v : ⊤ ≤ (q ≫ p) ⁻¹ᵁ V)
    (hr : (q ≫ p) ≫ b = 𝟙 _) (w : (q ≫ p) ≫ g = c ≫ σ) :
    q.ker = σ.ker.comap (p ≫ g) := by
  have : IsSeparated b := MorphismProperty.of_isPullback H inferInstance
  have : IsClosedImmersion (q ≫ p) := (q ≫ p).isClosedImmersion_of_comp_eq_id hr
  rw [cut_over_iso p V q v,section_cut H σ s _ hr w,comap_comp]
end

end
end EPI.FastChain.LineCover
