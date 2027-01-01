import EPIPaperISexticOriginalCobleGammaPlaneChartRatios

/-! Pass the verified native ring map through both actual Spec/chart
isomorphisms. This compares the same structural section pullback
over the original plane's full three chart opens. -/
noncomputable section
namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

abbrev literalGammaPlaneOpen (i : Fin 3) := Proj.basicOpen (planeGrade K) (planeY K i)
abbrev literalGammaSourceOpen (i : Fin 3) := Proj.basicOpen (grade K) (forms K i)

theorem literalGamma_sourceChart_le_planePreimage (i : Fin 3) :
    literalGammaSourceOpen K i ≤ (literalSexticOriginalToPlane K) ⁻¹ᵁ literalGammaPlaneOpen K i :=
  (literalSexticOriginalToPlane_full_preimage K i).ge

theorem literalGamma_plane_actual_chart_sections_comp (i : Fin 3) :
    Proj.awayToSection (planeGrade K) (planeY K i) ≫
      (literalSexticOriginalToPlane K).appLE (literalGammaPlaneOpen K i)
        (literalGammaSourceOpen K i) (literalGamma_sourceChart_le_planePreimage K i) =
    CommRingCat.ofHom (literalPullback K i) ≫ Proj.awayToSection (grade K) (forms K i) := by
  let U := literalGammaSourceOpen K i
  let W := literalGammaPlaneOpen K i
  let ν := literalSexticOriginalToPlane K
  let h := literalGamma_sourceChart_le_planePreimage K i
  let F := ν.resLE W U h
  let P := CommRingCat.of (PlaneChart K i)
  let S := CommRingCat.of (FormChart K i)
  let eW : W.toScheme ≅ Spec P :=
    Proj.basicOpenIsoSpec (planeGrade K) (planeY K i) (planeY_grade K i) Nat.zero_lt_one
  let eU : U.toScheme ≅ Spec S :=
    Proj.basicOpenIsoSpec (grade K) (forms K i) (forms_grade K i) (by decide : 0 < (6 : ℕ))
  let φ : P ⟶ S := CommRingCat.ofHom (literalPullback K i)
  let g := Spec.map φ
  have hLine : F ≫ eW.hom = eU.hom ≫ g := by
    let k : Spec P ⟶ Proj (planeGrade K) := literalSexticOriginalPlaneInclusion K i
    let _ : IsOpenImmersion k := inferInstanceAs (IsOpenImmersion
      (Proj.awayι (planeGrade K) (planeY K i) (planeY_grade K i) Nat.zero_lt_one))
    apply (cancel_mono k).mp
    have hk : k = eW.inv ≫ W.ι := rfl
    have hS : eU.hom ≫ literalSourceChartInclusion K i = U.ι := by
      change eU.hom ≫ eU.inv ≫ U.ι = U.ι
      exact eU.hom_inv_id_assoc U.ι
    calc
      (F ≫ eW.hom) ≫ k = F ≫ W.ι := by rw [hk,Category.assoc,eW.hom_inv_id_assoc]
      _ = U.ι ≫ ν := ν.resLE_comp_ι h
      _ = eU.hom ≫ (literalSourceChartInclusion K i ≫ ν) :=
        ((Category.assoc eU.hom (literalSourceChartInclusion K i) ν).symm.trans
          (congrArg (fun f => f ≫ ν) hS)).symm
      _ = (eU.hom ≫ g) ≫ k :=
        (congrArg (fun f => eU.hom ≫ f) (literalSexticOriginalToPlane_chart K i)).trans
          (Category.assoc eU.hom g k).symm
  let aW := Proj.awayToSection (planeGrade K) (planeY K i)
  let aU := Proj.awayToSection (grade K) (forms K i)
  let ρ := ν.appLE W U h
  have hWA : eW.hom.appTop = (Scheme.ΓSpecIso P).hom ≫ aW ≫ W.topIso.inv :=
    Proj.basicOpenToSpec_app_top _ _
  have hUA : eU.hom.appTop = (Scheme.ΓSpecIso S).hom ≫ aU ≫ U.topIso.inv :=
    Proj.basicOpenToSpec_app_top _ _
  have hFA : F.appTop = W.topIso.hom ≫ ρ ≫ U.topIso.inv := ν.resLE_app_top h
  have hAPP : eW.hom.appTop ≫ F.appTop = g.appTop ≫ eU.hom.appTop :=
    (Scheme.Hom.comp_appTop F eW.hom).symm.trans
      ((congrArg (fun f : U.toScheme ⟶ Spec P => f.appTop) hLine).trans
        (Scheme.Hom.comp_appTop eU.hom g))
  change aW ≫ ρ = φ ≫ aU
  apply (cancel_mono U.topIso.inv).mp
  apply (cancel_epi (Scheme.ΓSpecIso P).hom).mp
  calc
    _ = eW.hom.appTop ≫ F.appTop := by
      rw [hWA,hFA]
      simp only [Category.assoc,Iso.inv_hom_id_assoc]
    _ = g.appTop ≫ eU.hom.appTop := hAPP
    _ = _ := by
      rw [hUA, ← Category.assoc g.appTop, Scheme.ΓSpecIso_naturality φ]
      simp only [Category.assoc]

theorem literalGamma_plane_actual_section_ratio_power (i j : Fin 3) (d : ℕ) :
    ((literalSexticOriginalToPlane K).appLE (literalGammaPlaneOpen K i)
      (literalGammaSourceOpen K i) (literalGamma_sourceChart_le_planePreimage K i)).hom
        (((Proj.awayToSection (planeGrade K) (planeY K i)).hom (literalTargetRatio K i j))^d) =
      ((Proj.awayToSection (grade K) (forms K i)).hom (formRatio K i j))^d := by
  let ρ := (literalSexticOriginalToPlane K).appLE (literalGammaPlaneOpen K i)
    (literalGammaSourceOpen K i) (literalGamma_sourceChart_le_planePreimage K i)
  have h := congrArg (fun q : CommRingCat.of (PlaneChart K i) ⟶ Γ(Proj (grade K),literalGammaSourceOpen K i) =>
    q.hom (literalTargetRatio K i j)) (literalGamma_plane_actual_chart_sections_comp K i)
  have h' : ρ.hom ((Proj.awayToSection (planeGrade K) (planeY K i)).hom (literalTargetRatio K i j)) =
      (Proj.awayToSection (grade K) (forms K i)).hom (formRatio K i j) :=
    h.trans (congrArg (Proj.awayToSection (grade K) (forms K i)).hom (literalPullback_ratio_exact K i j))
  exact (map_pow ρ.hom _ d).trans (congrArg (fun f => f^d) h')

end EPIPaperISexticProj
