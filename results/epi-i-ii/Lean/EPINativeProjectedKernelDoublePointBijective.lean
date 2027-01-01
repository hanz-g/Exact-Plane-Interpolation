import EPINativeProjectedClosedJetFour
import EPINativeSpatialPointLineExtension
import EPINativeOriginalCrossingSpatialThickening
import EPIExtensionRow
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! For the actual finite projected kernel, an injective restriction to the
literal spatial double point is surjective as well. The target dimension
is derived from the actual split native row and native length-two point,
not assumed as a rank input. -/
namespace EPI.NativeProjectedClosedJet
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

/-- Actual split row sections on every positive spatial point power, using the literal length. -/
theorem actual_native_spatial_point_power_row_section_rank
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (M : InvertibleSheaf X)
    (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
    (q : Spec (.of k) ⟶ X) (hq : q ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (n : ℕ) (hn : n ≠ 0) :
    let J := q.ker^n
    let j := J.subschemeι
    let _ : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ (X ↘ Spec (.of k))⟩
    Module.Finite k Γ((Scheme.Modules.pullback j).obj R.E,⊤) ∧
      Module.finrank k Γ((Scheme.Modules.pullback j).obj R.E,⊤) = 2*n := by
  let J := q.ker^n
  let j := J.subschemeι
  let f := X ↘ Spec (.of k)
  let : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ f⟩
  let : IsSeparated f := inferInstanceAs (IsSeparated (X ↘ Spec (.of k)))
  let : IsClosedImmersion q := q.isClosedImmersion_of_comp_eq_id hq
  let : Algebra k Γ(J.subscheme,⊤) := (baseRingToGlobalSections k J.subscheme).toAlgebra
  have hLen : J.IsEffectiveCartier ∧ IsFinite (j ≫ f) ∧
      Module.Finite k Γ(J.subscheme,⊤) ∧ Module.finrank k Γ(J.subscheme,⊤) = n :=
    EPI.NativeSpatialMarkedCurveLength.actual_native_smooth_curve_rational_section_spatial_length
      k f q hq n
  let : Module.Finite k Γ(J.subscheme,⊤) := hLen.2.2.1
  let S : ShortComplex X.Modules := R.sc
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₁ :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit X
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃ := M.property
  obtain ⟨⟨spl⟩,⟨e₁⟩,⟨e₃⟩⟩ :=
    EPI.NativeSpatialPointLineExtension.actual_native_spatial_point_power_line_extension_split
      k q n hn S R.short
  let F := Scheme.Modules.pullback j
  let : F.PreservesZeroMorphisms :=
    inferInstanceAs ((Scheme.Modules.pullback j).PreservesZeroMorphisms)
  let P := S.map F
  let G := sectionsFunctor (⊤ : J.subscheme.Opens)
  let T := P.map G
  let sT : T.Splitting := spl.map G
  let e₁Γ : Γ(J.subscheme,⊤) ≃ₗ[Γ(J.subscheme,⊤)] Γ(P.X₁,⊤) :=
    (G.mapIso e₁).toLinearEquiv
  let e₃Γ : Γ(J.subscheme,⊤) ≃ₗ[Γ(J.subscheme,⊤)] Γ(P.X₃,⊤) :=
    (G.mapIso e₃).toLinearEquiv
  let eΓ : Γ(P.X₂,⊤) ≃ₗ[Γ(J.subscheme,⊤)] Γ(P.X₁,⊤) × Γ(P.X₃,⊤) :=
    (sT.isoBinaryBiproduct ≪≫ ModuleCat.biprodIsoProd T.X₁ T.X₃).toLinearEquiv
  let eR : Γ(F.obj R.E,⊤) ≃ₗ[Γ(J.subscheme,⊤)] Γ(J.subscheme,⊤) × Γ(J.subscheme,⊤) :=
    eΓ.trans (LinearEquiv.prodCongr e₁Γ.symm e₃Γ.symm)
  let eK : Γ(F.obj R.E,⊤) ≃ₗ[k] Γ(J.subscheme,⊤) × Γ(J.subscheme,⊤) :=
    { toEquiv := eR.toEquiv
      map_add' := eR.map_add
      map_smul' := by
        intro a x
        change eR (baseRingToGlobalSections k J.subscheme a • x) =
          baseRingToGlobalSections k J.subscheme a • eR x
        exact eR.map_smul _ _ }
  let : Module.Finite k Γ(F.obj R.E,⊤) := Module.Finite.equiv eK.symm
  have hRank : Module.finrank k Γ(F.obj R.E,⊤) = 2*n :=
    eK.finrank_eq.trans (by rw [Module.finrank_prod, hLen.2.2.2]; omega)
  exact ⟨inferInstance,hRank⟩

theorem actual_native_projected_kernel_double_point_bijective
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (M : InvertibleSheaf X)
    (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
    (D : X.IdealSheafData)
    (q : Spec (.of k) ⟶ X) (hq : q ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hFour : EPI.NativeProjectedClosedJet.FourData k R.E M.obj D R.p)
    (hInject : let j := (q.ker^2).subschemeι
      ∀ x : Γ(R.E,⊤),
        ((Scheme.Modules.pullback D.subschemeι).map R.p).app ⊤
          (D.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ D.subschemeι.preimage_top.ge x) = 0 →
        j.pullbackSectionsLE R.E ⊤ ⊤ j.preimage_top.ge x = 0 → x = 0) :
    let J := q.ker^2
    let j := J.subschemeι
    let _ : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ (X ↘ Spec (.of k))⟩
    let _ : Module k Γ(R.E,⊤) := Scheme.Modules.globalSectionsBaseModule k X R.E
    ∃ B₀ : Submodule k Γ(R.E,⊤),
      Module.Finite k Γ(R.E,⊤) ∧ Module.Finite k B₀ ∧
      (∀ x : Γ(R.E,⊤), x ∈ B₀ ↔
        ((Scheme.Modules.pullback D.subschemeι).map R.p).app ⊤
          (D.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ D.subschemeι.preimage_top.ge x) = 0) ∧
      Module.finrank k B₀ = 4 ∧
      Module.Finite k Γ((Scheme.Modules.pullback j).obj R.E,⊤) ∧
      Module.finrank k Γ((Scheme.Modules.pullback j).obj R.E,⊤) = 4 ∧
      Function.Bijective (fun x : B₀ =>
        j.pullbackSectionsLE R.E ⊤ ⊤ j.preimage_top.ge x.val) := by
  let J := q.ker^2
  let j := J.subschemeι
  let : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ (X ↘ Spec (.of k))⟩
  let : j.IsOver (Spec (.of k)) := ⟨rfl⟩
  let : Module k Γ(R.E,⊤) := Scheme.Modules.globalSectionsBaseModule k X R.E
  let F := Scheme.Modules.pullback j
  have hTarget := actual_native_spatial_point_power_row_section_rank k M R q hq 2 (by decide)
  let : Module.Finite k Γ(F.obj R.E,⊤) := hTarget.1
  have hRank : Module.finrank k Γ(F.obj R.E,⊤) = 4 := hTarget.2
  obtain ⟨B₀,hVF,hBF,hMem,h4⟩ := hFour
  let : Module.Finite k Γ(R.E,⊤) := hVF
  let : Module.Finite k B₀ := hBF
  let : Module Γ(X,⊤) Γ(R.E,⊤) :=
    inferInstanceAs (Module Γ(X,⊤) ((sectionsFunctor (⊤ : X.Opens)).obj R.E))
  let : Module Γ(J.subscheme,⊤) Γ(F.obj R.E,⊤) :=
    inferInstanceAs (Module Γ(J.subscheme,⊤)
      ((sectionsFunctor (⊤ : J.subscheme.Opens)).obj (F.obj R.E)))
  let ev := j.pullbackSectionsLE R.E ⊤ ⊤ j.preimage_top.ge
  have hScalar (a : k) :
      (j.appLE ⊤ ⊤ j.preimage_top.ge).hom (baseRingToGlobalSections k X a) =
        baseRingToGlobalSections k J.subscheme a := by
    have hEq : j.appLE ⊤ ⊤ j.preimage_top.ge = j.appTop := j.appLE_eq_app
    exact (congrArg (fun u : Γ(X,⊤) ⟶ Γ(J.subscheme,⊤) =>
      u.hom (baseRingToGlobalSections k X a)) hEq).trans
        (j.appTop_baseRingToGlobalSections (R := k) a)
  let evK : Γ(R.E,⊤) →ₗ[k] Γ(F.obj R.E,⊤) :=
    { toFun := ev
      map_add' := map_add ev
      map_smul' := fun a x => by
        change ev (baseRingToGlobalSections k X a • x) =
          baseRingToGlobalSections k J.subscheme a • ev x
        exact (ev.map_smulₛₗ _ _).trans
          (congrArg (fun c : Γ(J.subscheme,⊤) => c • ev x) (hScalar a)) }
  let v : B₀ →ₗ[k] Γ(F.obj R.E,⊤) := evK.comp B₀.subtype
  have hInj : Function.Injective v := by
    intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hInject (x.val-y.val)
    · exact (hMem _).mp (B₀.sub_mem x.property y.property)
    · change evK (x.val-y.val) = 0
      have he : evK x.val = evK y.val := h
      exact (map_sub evK _ _).trans (sub_eq_zero.mpr he)
  have hDim : Module.finrank k B₀ = Module.finrank k Γ(F.obj R.E,⊤) := h4.trans hRank.symm
  have hSurj : Function.Surjective v :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hInj
  exact ⟨B₀,hVF,hBF,hMem,h4,inferInstance,hRank,⟨hInj,hSurj⟩⟩

end
end EPI.NativeProjectedClosedJet
