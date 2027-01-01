import EPIActualNativeProductFrameReplacement
import EPIActualNativeFrameCommonRefinement

/-! Normalize physical target frames only on the smaller genuine
closed open. A canonical horizontal basis need not extend to the
larger native overlap. This consumes the previously normalized
transition on that overlap and only transports it. -/
noncomputable section
namespace EPI.ActualNativeProductFrameReplacement
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem replace_native_horizontal_frame_twice
    {X : Scheme.{u}} {A B : X.Modules}
    (a d c : O X ≅ A) (b : O X ≅ B) :
    replaceNativeProductHorizontalFrame d c (replaceNativeProductHorizontalFrame a d b) =
      replaceNativeProductHorizontalFrame a c b := by
  apply Iso.ext
  change ((c.hom ≫ d.inv) ≫ ((d.hom ≫ a.inv) ≫ b.hom)) = ((c.hom ≫ a.inv) ≫ b.hom)
  simp only [Category.assoc,Iso.inv_hom_id_assoc]

theorem actual_native_normalized_product_transition_on_refinement
    {X : Scheme.{u}} {A B : X.Modules} {T H : X.Opens} (l : T ≤ H)
    (a₀ a₁ d : O H.toScheme ≅ A.restrict H.ι)
    (b₀ b₁ : O H.toScheme ≅ B.restrict H.ι) (z : Γ(H.toScheme,⊤))
    (h : (replaceNativeProductHorizontalFrame a₁ d b₁).hom =
      (O H.toScheme).globalSectionsSmul z ≫ (replaceNativeProductHorizontalFrame a₀ d b₀).hom)
    (c₀ c₁ : O T.toScheme ≅ A.restrict T.ι) (r : Γ(T.toScheme,⊤))
    (hc : c₁.hom = (O T.toScheme).globalSectionsSmul r ≫ c₀.hom) :
    (replaceNativeProductHorizontalFrame (restrictNativeFrame A (homOfLE l) a₁) c₁
      (restrictNativeFrame B (homOfLE l) b₁)).hom =
      (O T.toScheme).globalSectionsSmul (((X.homOfLE l).appTop z)*r) ≫
        (replaceNativeProductHorizontalFrame (restrictNativeFrame A (homOfLE l) a₀) c₀
          (restrictNativeFrame B (homOfLE l) b₀)).hom := by
  let a₀' := restrictNativeFrame A (homOfLE l) a₀
  let a₁' := restrictNativeFrame A (homOfLE l) a₁
  let d' := restrictNativeFrame A (homOfLE l) d
  let b₀' := restrictNativeFrame B (homOfLE l) b₀
  let b₁' := restrictNativeFrame B (homOfLE l) b₁
  let n₀ := replaceNativeProductHorizontalFrame a₀' d' b₀'
  let n₁ := replaceNativeProductHorizontalFrame a₁' d' b₁'
  let x := (X.homOfLE l).appTop z
  have hh := actual_over_site_frame_scalar_restrict B l
    (replaceNativeProductHorizontalFrame a₀ d b₀)
    (replaceNativeProductHorizontalFrame a₁ d b₁) z h
  rw [actual_native_product_frame_replacement_restrict, actual_native_product_frame_replacement_restrict] at hh
  have hd : d'.hom = (O T.toScheme).globalSectionsSmul (1 : Γ(T.toScheme,⊤)) ≫ d'.hom :=
    ((congrArg (fun g => g ≫ d'.hom) (globalSectionsSmul_one (O T.toScheme))).trans
      (Category.id_comp _)).symm
  have hn : n₁.hom = (O T.toScheme).globalSectionsSmul (x*1) ≫ n₀.hom := by
    rw [mul_one]
    exact hh
  have out := actual_native_product_frame_replacement_transition d' d' c₀ c₁ n₀ n₁ x 1 r hd hc hn
  change (replaceNativeProductHorizontalFrame d' c₁ (replaceNativeProductHorizontalFrame a₁' d' b₁')).hom =
    (O T.toScheme).globalSectionsSmul (x*r) ≫
      (replaceNativeProductHorizontalFrame d' c₀ (replaceNativeProductHorizontalFrame a₀' d' b₀')).hom at out
  rw [replace_native_horizontal_frame_twice a₁' d' c₁ b₁',
      replace_native_horizontal_frame_twice a₀' d' c₀ b₀'] at out
  exact out

end EPI.ActualNativeProductFrameReplacement
