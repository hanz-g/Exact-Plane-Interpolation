import EPINativeProjectedKernelDoublePointBijective
import EPINativeSpatialDoubleReduction
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

/-! The same actual reduced-point evaluation theorem, after isolating the
geometric double-to-point reduction. The one-field proposition fixes the
native scalar action and dependent B₀ once; its field is the unchanged
raw endpoint. No affine-basechange elaboration inside the finite-rank
proof. -/
namespace EPI.NativeProjectedClosedJet
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

structure PointEvaluationData
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (M : InvertibleSheaf X)
    (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
    (q : Spec (.of k) ⟶ X) : Prop where
  data :
    let _ : Module k Γ(R.E,⊤) := Scheme.Modules.globalSectionsBaseModule k X R.E
    ∀ (B₀ : Submodule k Γ(R.E,⊤)) [Module.Finite k B₀],
      Module.finrank k B₀ = 4 →
      Function.Bijective (fun x : B₀ =>
        (q.ker^2).subschemeι.pullbackSectionsLE R.E ⊤ ⊤
          (q.ker^2).subschemeι.preimage_top.ge x.val) →
      let J := q.ker^1
      let j := J.subschemeι
      let _ : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ (X ↘ Spec (.of k))⟩
      Module.Finite k Γ((Scheme.Modules.pullback j).obj R.E,⊤) ∧
      Module.finrank k Γ((Scheme.Modules.pullback j).obj R.E,⊤) = 2 ∧
      Function.Surjective (fun x : B₀ =>
        j.pullbackSectionsLE R.E ⊤ ⊤ j.preimage_top.ge x.val) ∧
      ∃ B_q : Submodule k B₀, Module.Finite k B_q ∧ Module.finrank k B_q = 2 ∧
        (∀ x : B₀, x ∈ B_q ↔
          j.pullbackSectionsLE R.E ⊤ ⊤ j.preimage_top.ge x.val = 0)

theorem actual_native_projected_kernel_point_evaluation
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (M : InvertibleSheaf X)
    (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
    (q : Spec (.of k) ⟶ X) (hq : q ≫ (X ↘ Spec (.of k)) = 𝟙 _) :
    PointEvaluationData k M R q := by
  let J := q.ker^1
  let j := J.subschemeι
  let H := q.ker^2
  let i := H.subschemeι
  let f := X ↘ Spec (.of k)
  let : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ f⟩
  let : j.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hU : Scheme.Modules.isFiniteLocallyFree X (SheafOfModules.unit X.ringCatSheaf) :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_unit
  let W := (InvertibleSheaf.toFiniteLocallyFree X).obj M
  have hV : Scheme.Modules.isFiniteLocallyFree X R.E :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact R.short hU W.property
  let : R.E.IsQuasicoherent := Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree R.E hV
  obtain ⟨ρ,hρ,hRead,_⟩ :=
    EPI.NativeSpatialDoubleReduction.actual_native_spatial_double_point_reduction k R.E q hq
  let Y := Γ((Scheme.Modules.pullback j).obj R.E,⊤)
  have hTarget := actual_native_spatial_point_power_row_section_rank k M R q hq 1 (by decide)
  let : Module.Finite k Y := hTarget.1
  have hRank : Module.finrank k Y = 2 := hTarget.2
  refine ⟨?_⟩
  intro _scalar B₀ hFin h4 hDouble
  let : Module k Γ(R.E,⊤) := Scheme.Modules.globalSectionsBaseModule k X R.E
  let : Module.Finite k B₀ := hFin
  let : Module Γ(X,⊤) Γ(R.E,⊤) :=
    inferInstanceAs (Module Γ(X,⊤) ((sectionsFunctor (⊤ : X.Opens)).obj R.E))
  let : Module Γ(J.subscheme,⊤) Y :=
    inferInstanceAs (Module Γ(J.subscheme,⊤)
      ((sectionsFunctor (⊤ : J.subscheme.Opens)).obj ((Scheme.Modules.pullback j).obj R.E)))
  let ev := j.pullbackSectionsLE R.E ⊤ ⊤ j.preimage_top.ge
  have hScalar (c : k) :
      (j.appLE ⊤ ⊤ j.preimage_top.ge).hom (baseRingToGlobalSections k X c) =
        baseRingToGlobalSections k J.subscheme c := by
    have hEq : j.appLE ⊤ ⊤ j.preimage_top.ge = j.appTop := j.appLE_eq_app
    exact (congrArg (fun u : Γ(X,⊤) ⟶ Γ(J.subscheme,⊤) =>
      u.hom (baseRingToGlobalSections k X c)) hEq).trans
        (j.appTop_baseRingToGlobalSections (R := k) c)
  let evK : Γ(R.E,⊤) →ₗ[k] Y :=
    { toFun := ev
      map_add' := map_add ev
      map_smul' := fun c x => by
        change ev (baseRingToGlobalSections k X c • x) =
          baseRingToGlobalSections k J.subscheme c • ev x
        exact (ev.map_smulₛₗ _ _).trans
          (congrArg (fun r : Γ(J.subscheme,⊤) => r • ev x) (hScalar c)) }
  let v : B₀ →ₗ[k] Y := evK.comp B₀.subtype
  have hSurj : Function.Surjective v := by
    intro z
    obtain ⟨t,ht⟩ := hρ z
    obtain ⟨x,hx⟩ := hDouble.surjective t
    refine ⟨x,?_⟩
    change ev x.val = z
    exact (hRead x.val).symm.trans
      ((congrArg (fun a : Γ((Scheme.Modules.pullback i).obj R.E,⊤) => ρ a) hx).trans ht)
  have hRange : v.range = ⊤ := LinearMap.range_eq_top.mpr hSurj
  have hRK := LinearMap.finrank_range_add_finrank_ker v
  rw [hRange,finrank_top,hRank,h4] at hRK
  have hDim : Module.finrank k v.ker = 2 := by omega
  exact ⟨inferInstance,hRank,hSurj,v.ker,inferInstance,hDim,fun _ => Iff.rfl⟩

end
end EPI.NativeProjectedClosedJet
