import EPIPaperICommonNestedConormalExact094

/-! I 2.6. The differential of the actual ambient equations gives both commuting squares. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.Coble.TwoWeights.BridgeComparison
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}} (j : X ⟶ Y) (I : X.IdealSheafData)

section
/-! Paper I, Proposition 2.6. Pull back the intrinsic conormal differential through a factorization. -/
variable (i : Z ⟶ X) (k : X ⟶ Y) (M : Y.Modules)

theorem iter_ext {N : Z.Modules} {f g : (pullback i).obj ((pullback k).obj M) ⟶ N}
    (h : ∀ (U : Y.Opens) (s : Γ(M,U)),
      f.app (i ⁻¹ᵁ k ⁻¹ᵁ U) (i.pullbackSections _ _ (k.pullbackSections M U s)) =
      g.app (i ⁻¹ᵁ k ⁻¹ᵁ U) (i.pullbackSections _ _ (k.pullbackSections M U s))) :
    f = g := by
  apply (cancel_epi ((pullbackComp i k).inv.app M)).mp
  apply pullback_hom_ext
  intro U s
  rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    k.pullbackSections_comp]
  exact h U s

theorem iter_hom (U : Y.Opens) (s : Γ(M,U)) :
    ((pullbackComp i k).hom.app M).app ((i ≫ k) ⁻¹ᵁ U)
      (i.pullbackSections _ _ (k.pullbackSections M U s)) =
    (i ≫ k).pullbackSections M U s := by
  rw [← k.pullbackSections_comp,← ConcreteCategory.comp_apply,← Hom.comp_app,
    Iso.inv_hom_id_app,Hom.id_app,ConcreteCategory.id_apply]

/-- Restrict the intrinsic conormal differential along any factorization
of a morphism through the given closed subscheme. -/
theorem differential_along (K : Type u) [Field K] [Y.Over (Spec (.of K))]
    (H : Y.IdealSheafData) (q : Z ⟶ Y) (v : Z ⟶ H.subscheme)
    (hv : v ≫ H.subschemeι = q) :
    ∃ d : (pullback q).obj H.sheaf ⟶ (pullback q).obj (Y.relativeDifferentials K),
      ∀ (U : Y.Opens) (s : Γ(H.sheaf,U)),
        d.app (q ⁻¹ᵁ U) (q.pullbackSections H.sheaf U s) =
          q.pullbackSections (Y.relativeDifferentials K) U
            ((Y.universalDerivation K).d (H.sheafι.app U s)) := by
  subst q
  refine ⟨(pullbackComp v H.subschemeι).inv.app H.sheaf ≫
    (pullback v).map (H.conormalMap K) ≫ (pullbackComp v H.subschemeι).hom.app _, ?_⟩
  intro U s
  rw [Hom.comp_app,ConcreteCategory.comp_apply,Hom.comp_app,ConcreteCategory.comp_apply,
    H.subschemeι.pullbackSections_comp]
  have k := v.pullbackSections_naturality _ (H.subschemeι ⁻¹ᵁ U) (H.conormalMap K)
    (H.subschemeι.pullbackSections H.sheaf U s)
  rw [H.conormalMap_app_pullbackSections] at k
  exact (congrArg (((pullbackComp v H.subschemeι).hom.app (Y.relativeDifferentials K)).app
    ((v ≫ H.subschemeι) ⁻¹ᵁ U)).hom k).trans (iter_hom v H.subschemeι _ U _)
end

section
/-! Paper I, Proposition 2.6. Differentiate all equations of the curve in the ambient scheme. -/
variable (K : Type u) [Field K] [Y.Over (Spec (.of K))]

/-- This is the actual differential of equations of the curve in
the total space, with the pullback written as two successive steps. -/
def OnEquations (d : twice j I (ambientIdeal j I).sheaf ⟶ twice j I (Y.relativeDifferentials K)) : Prop :=
  ∀ (U : Y.Opens) (s : Γ((ambientIdeal j I).sheaf,U)),
    d.app (I.subschemeι ⁻¹ᵁ j ⁻¹ᵁ U)
      (I.subschemeι.pullbackSections _ _ (j.pullbackSections _ U s)) =
    I.subschemeι.pullbackSections _ _ (j.pullbackSections (Y.relativeDifferentials K) U
      ((Y.universalDerivation K).d ((ambientIdeal j I).sheafι.app U s)))

theorem equations :
    ∃ d : twice j I (ambientIdeal j I).sheaf ⟶ twice j I (Y.relativeDifferentials K),
      OnEquations j I K d := by
  let q := I.subschemeι ≫ j
  obtain ⟨a,h⟩ := differential_along K (ambientIdeal j I) q q.toImage q.toImage_imageι
  let e := pullbackComp I.subschemeι j
  refine ⟨e.hom.app _ ≫ a ≫ e.inv.app _,fun U s => ?_⟩
  rw [Hom.comp_app,ConcreteCategory.comp_apply, Hom.comp_app,ConcreteCategory.comp_apply]
  have k := congrArg (a.app (q ⁻¹ᵁ U)).hom (iter_hom I.subschemeι j _ U s)
  exact (congrArg ((e.inv.app (Y.relativeDifferentials K)).app (q ⁻¹ᵁ U)).hom
    (k.trans (h U s))).trans (j.pullbackSections_comp _ U I.subschemeι _)
end

section
/-! Paper I, Proposition 2.6. Both commutative squares for differential and restriction of equations. -/
open TauCeti.AlgebraicGeometry (cotangentMap cotangentMap_app_pullbackSections_d)
variable (K : Type u) [Field K] [Y.Over (Spec (.of K))]
  {d : twice j I (ambientIdeal j I).sheaf ⟶ twice j I (Y.relativeDifferentials K)}
  (h : OnEquations j I K d)

include h

theorem equations_left
    (c : (pullback j).obj j.ker.sheaf ⟶ (pullback j).obj (Y.relativeDifferentials K))
    (hc : ∀ (U : Y.Opens) (s : Γ(j.ker.sheaf,U)),
      c.app (j ⁻¹ᵁ U) (j.pullbackSections j.ker.sheaf U s) =
        j.pullbackSections (Y.relativeDifferentials K) U
          ((Y.universalDerivation K).d (j.ker.sheafι.app U s))) :
    inc j I ≫ d = (pullback I.subschemeι).map c := by
  apply iter_ext I.subschemeι j j.ker.sheaf
  intro U s
  unfold inc
  rw [Hom.comp_app,ConcreteCategory.comp_apply,I.subschemeι.pullbackSections_naturality,
    j.pullbackSections_naturality,h U,j.ker.sheafι_app_sheafHomOfLE_app,
    I.subschemeι.pullbackSections_naturality,hc U]

variable [X.Over (Spec (.of K))] [j.IsOver (Spec (.of K))] [IsClosedImmersion j]

theorem equations_right :
    d ≫ (pullback I.subschemeι).map (cotangentMap K j) =
      out j I ≫ I.conormalMap K := by
  apply iter_ext I.subschemeι j (ambientIdeal j I).sheaf
  intro U s
  unfold out
  rw [Hom.comp_app,ConcreteCategory.comp_apply,Hom.comp_app,ConcreteCategory.comp_apply,
    h U,I.subschemeι.pullbackSections_naturality,
    I.subschemeι.pullbackSections_naturality,I.conormalMap_app_pullbackSections]
  apply congrArg (I.subschemeι.pullbackSections _ _)
  refine (cotangentMap_app_pullbackSections_d K j U ((ambientIdeal j I).sheafι.app U s)).trans ?_
  exact congrArg (X.universalDerivation K).d
    (cut_section j (ambientIdeal j I) I (image_cut j I) U s).symm
end

end
end EPI.Incidence.NormalDirections.Nested
