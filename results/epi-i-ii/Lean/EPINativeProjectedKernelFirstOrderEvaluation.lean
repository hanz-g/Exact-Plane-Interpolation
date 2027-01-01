import EPINativeProjectedKernelPointEvaluation
import EPINativeClosedBundleSectionKernel
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import EPINativeIdealLiftSquare
/-! Native first-order evaluation of the actual two-dimensional point kernel.
A section vanishing at the reduced point lifts uniquely into the actual
ideal tensor; if its derivative vanishes, the real ideal product forces
it to vanish on the same doubled point, where the original projected
kernel was injective. The target dimension is derived, not assumed. -/
namespace EPI.NativeProjectedClosedJet
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

/-- The kernel comparison uses only an effective Cartier ideal, its square and
the dimension on the reduced subscheme. -/
private theorem basisOnFirstLayer
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (J H : X.IdealSheafData) (hPow : J*J = H)
    (hJ : J.IsEffectiveCartier) (E : X.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree X E)
    (rank : let _ : J.subscheme.Over (Spec (.of k)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of k))⟩
            let A := (Scheme.Modules.pullback J.subschemeι).obj (E ⊗ J.sheaf)
            Module.Finite k Γ(A,⊤) ∧ Module.finrank k Γ(A,⊤) = 2)
    (B₀ : let _ : Module k Γ(E,⊤) := Scheme.Modules.globalSectionsBaseModule k X E;
           Submodule k Γ(E,⊤))
    (B_q : Submodule k B₀) [Module.Finite k B_q]
    (h2 : Module.finrank k B_q = 2)
    (hDouble : Function.Injective (fun x : B₀ =>
      H.subschemeι.pullbackSectionsLE E ⊤ ⊤
        H.subschemeι.preimage_top.ge x.val))
    (hMem : ∀ x : B₀, x ∈ B_q ↔
      J.subschemeι.pullbackSectionsLE E ⊤ ⊤
        J.subschemeι.preimage_top.ge x.val = 0) :
    let j := J.subschemeι
    let _ : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ (X ↘ Spec (.of k))⟩
    let W : X.Modules := E ⊗ J.sheaf
    let _ : Module k Γ(W,⊤) := Scheme.Modules.globalSectionsBaseModule k X W
    let t : W ⟶ E := E ◁ J.sheafι ≫ (ρ_ E).hom
    ∃ d : B_q →ₗ[k] Γ((Scheme.Modules.pullback j).obj W,⊤),
      Function.Bijective d ∧
      (∀ x : B_q, ∃! y : Γ(W,⊤), (Scheme.Modules.Hom.app (X := X) t ⊤) y = x.val.val ∧
        d x = j.pullbackSectionsLE W ⊤ ⊤ j.preimage_top.ge y) := by
  let : Module k Γ(E,⊤) := Scheme.Modules.globalSectionsBaseModule k X E
  let j := J.subschemeι
  let f := X ↘ Spec (.of k)
  let : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ f⟩
  let : j.IsOver (Spec (.of k)) := ⟨rfl⟩
  let V : FiniteLocallyFreeSheaf X := ⟨E,hV⟩
  let W : X.Modules := E ⊗ J.sheaf
  let : Module k Γ(W,⊤) := Scheme.Modules.globalSectionsBaseModule k X W
  let i : W ⟶ E := E ◁ J.sheafι ≫ (ρ_ E).hom
  have hI : Function.Injective ((Scheme.Modules.Hom.app (X := X) i ⊤)) :=
    idealApp_injective J V
  have hLift (x : B_q) : ∃! y : Γ(W,⊤), (Scheme.Modules.Hom.app (X := X) i ⊤) y = x.val.val :=
    (EPI.NativeClosedBundleSectionKernel.actual_native_closed_bundle_section_kernel J V x.val.val).mp
      ((hMem x.val).mp x.property)
  let l (x : B_q) : Γ(W,⊤) := Classical.choose (hLift x).exists
  have hl (x : B_q) : (Scheme.Modules.Hom.app (X := X) i ⊤) (l x) = x.val.val := Classical.choose_spec (hLift x).exists
  let : Module Γ(X,⊤) Γ(W,⊤) :=
    inferInstanceAs (Module Γ(X,⊤) ((sectionsFunctor (⊤ : X.Opens)).obj W))
  let : Module Γ(X,⊤) Γ(E,⊤) :=
    inferInstanceAs (Module Γ(X,⊤) ((sectionsFunctor (⊤ : X.Opens)).obj E))
  let lK : B_q →ₗ[k] Γ(W,⊤) :=
    { toFun := l
      map_add' := fun x y => hI ((hl (x+y)).trans
        ((_root_.map_add (i.app ⊤).hom _ _).trans (congrArg₂ (· + ·) (hl x) (hl y))).symm)
      map_smul' := fun c x => by
        apply hI
        refine (hl (c • x)).trans ?_
        change baseRingToGlobalSections k X c • x.val.val =
          (i.app ⊤) (baseRingToGlobalSections k X c • l x)
        exact (congrArg (fun z : Γ(E,⊤) => baseRingToGlobalSections k X c • z)
          (hl x).symm).trans ((i.val.app (Opposite.op ⊤)).hom.map_smul (baseRingToGlobalSections k X c) (l x)).symm }
  let F := Scheme.Modules.pullback j
  let : Module Γ(J.subscheme,⊤) Γ(F.obj W,⊤) :=
    inferInstanceAs (Module Γ(J.subscheme,⊤)
      ((sectionsFunctor (⊤ : J.subscheme.Opens)).obj (F.obj W)))
  let ev := j.pullbackSectionsLE W ⊤ ⊤ j.preimage_top.ge
  have hScalar (c : k) :
      (j.appLE ⊤ ⊤ j.preimage_top.ge).hom (baseRingToGlobalSections k X c) =
        baseRingToGlobalSections k J.subscheme c := by
    have hEq : j.appLE ⊤ ⊤ j.preimage_top.ge = j.appTop := j.appLE_eq_app
    exact (congrArg (fun u : Γ(X,⊤) ⟶ Γ(J.subscheme,⊤) =>
      u.hom (baseRingToGlobalSections k X c)) hEq).trans
        (j.appTop_baseRingToGlobalSections (R := k) c)
  let evK : Γ(W,⊤) →ₗ[k] Γ(F.obj W,⊤) :=
    { toFun := ev
      map_add' := map_add ev
      map_smul' := fun c x => by
        change ev (baseRingToGlobalSections k X c • x) =
          baseRingToGlobalSections k J.subscheme c • ev x
        exact (ev.map_smulₛₗ _ _).trans
          (congrArg (fun r : Γ(J.subscheme,⊤) => r • ev x) (hScalar c)) }
  let d : B_q →ₗ[k] Γ(F.obj W,⊤) := evK.comp lK
  have hzero (z : B_q) (hz : d z = 0) : z = 0 := by
    have hEval := idealLift_square J H hPow hJ E hV z.val.val (l z) (hl z) hz
    apply Subtype.ext
    apply hDouble
    exact hEval.trans (map_zero (H.subschemeι.pullbackSectionsLE E ⊤ ⊤
      H.subschemeι.preimage_top.ge)).symm
  have hInj : Function.Injective d := by
    intro x y h
    apply sub_eq_zero.mp
    exact hzero (x-y) ((map_sub d x y).trans (sub_eq_zero.mpr h))
  let : Module.Finite k Γ(F.obj W,⊤) := rank.1
  have hRank : Module.finrank k Γ(F.obj W,⊤) = 2 := rank.2
  have hDim : Module.finrank k B_q = Module.finrank k Γ(F.obj W,⊤) := h2.trans hRank.symm
  have hSurj : Function.Surjective d :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hInj
  refine ⟨d,⟨hInj,hSurj⟩,?_⟩
  intro x
  exact ⟨l x,⟨hl x,rfl⟩,fun y hy => hI (hy.1.trans (hl x).symm)⟩

theorem actual_native_projected_kernel_first_order_evaluation
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (M : InvertibleSheaf X)
    (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
    (q : Spec (.of k) ⟶ X) (hq : q ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (B₀ : let _ : Module k Γ(R.E,⊤) := Scheme.Modules.globalSectionsBaseModule k X R.E;
           Submodule k Γ(R.E,⊤))
    (B_q : Submodule k B₀) [Module.Finite k B_q]
    (h2 : Module.finrank k B_q = 2)
    (hDouble : Function.Injective (fun x : B₀ =>
      (q.ker^2).subschemeι.pullbackSectionsLE R.E ⊤ ⊤
        (q.ker^2).subschemeι.preimage_top.ge x.val))
    (hMem : ∀ x : B₀, x ∈ B_q ↔
      (q.ker^1).subschemeι.pullbackSectionsLE R.E ⊤ ⊤
        (q.ker^1).subschemeι.preimage_top.ge x.val = 0) :
    let J := q.ker^1
    let j := J.subschemeι
    let _ : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ (X ↘ Spec (.of k))⟩
    let W : X.Modules := R.E ⊗ J.sheaf
    let _ : Module k Γ(W,⊤) := Scheme.Modules.globalSectionsBaseModule k X W
    let t : W ⟶ R.E := R.E ◁ J.sheafι ≫ (ρ_ R.E).hom
    ∃ d : B_q →ₗ[k] Γ((Scheme.Modules.pullback j).obj W,⊤),
      Function.Bijective d ∧
      (∀ x : B_q, ∃! y : Γ(W,⊤), (Scheme.Modules.Hom.app (X := X) t ⊤) y = x.val.val ∧
        d x = j.pullbackSectionsLE W ⊤ ⊤ j.preimage_top.ge y) := by
  let : Module k Γ(R.E,⊤) := Scheme.Modules.globalSectionsBaseModule k X R.E
  let J := q.ker^1
  let H := q.ker^2
  let j := J.subschemeι
  let f := X ↘ Spec (.of k)
  let : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ f⟩
  let : j.IsOver (Spec (.of k)) := ⟨rfl⟩
  let : IsSeparated f := inferInstanceAs (IsSeparated (X ↘ Spec (.of k)))
  let : IsClosedImmersion q := q.isClosedImmersion_of_comp_eq_id hq
  have hLen := EPI.NativeSpatialMarkedCurveLength.actual_native_smooth_curve_rational_section_spatial_length
    k f q hq 1
  have hJ : J.IsEffectiveCartier := hLen.1
  have hUnit : Scheme.Modules.isFiniteLocallyFree X (SheafOfModules.unit X.ringCatSheaf) :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_unit
  let M₀ := (InvertibleSheaf.toFiniteLocallyFree X).obj M
  have hV : Scheme.Modules.isFiniteLocallyFree X R.E :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact R.short hUnit M₀.property
  let W : X.Modules := R.E ⊗ J.sheaf
  let F := Scheme.Modules.pullback j
  let S : ShortComplex X.Modules :=
    ShortComplex.mk (biprod.inl : J.sheaf ⟶ J.sheaf ⊞ J.sheaf)
      (biprod.snd : J.sheaf ⊞ J.sheaf ⟶ J.sheaf) (by simp)
  have hS : S.ShortExact := (ShortComplex.Splitting.ofHasBinaryBiproduct J.sheaf J.sheaf).shortExact
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₁ := hJ.toInvertibleSheaf.property
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃ := hJ.toInvertibleSheaf.property
  obtain ⟨_,⟨eJ⟩,_⟩ :=
    EPI.NativeSpatialPointLineExtension.actual_native_spatial_point_power_line_extension_split
      k q 1 (by decide) S hS
  let e : F.obj W ≅ F.obj R.E :=
    (Functor.Monoidal.μIso F R.E J.sheaf).symm ≪≫
      whiskerLeftIso (F.obj R.E) eJ.symm ≪≫ (ρ_ (F.obj R.E))
  let eΓ : Γ(F.obj W,⊤) ≃ₗ[Γ(J.subscheme,⊤)] Γ(F.obj R.E,⊤) :=
    ((sectionsFunctor (⊤ : J.subscheme.Opens)).mapIso e).toLinearEquiv
  let eK : Γ(F.obj W,⊤) ≃ₗ[k] Γ(F.obj R.E,⊤) :=
    { toEquiv := eΓ.toEquiv
      map_add' := eΓ.map_add
      map_smul' := by
        intro c x
        change eΓ (baseRingToGlobalSections k J.subscheme c • x) =
          baseRingToGlobalSections k J.subscheme c • eΓ x
        exact eΓ.map_smul _ _ }
  have hTarget := actual_native_spatial_point_power_row_section_rank k M R q hq 1 (by decide)
  let : Module.Finite k Γ(F.obj R.E,⊤) := hTarget.1
  let : Module.Finite k Γ(F.obj W,⊤) := Module.Finite.equiv eK.symm
  have hRank : Module.finrank k Γ(F.obj W,⊤) = 2 := eK.finrank_eq.trans hTarget.2
  exact basisOnFirstLayer k J H (by simp [J,H,pow_two]) hJ R.E hV
    ⟨inferInstanceAs (Module.Finite k Γ(F.obj W,⊤)),hRank⟩ B₀ B_q h2 hDouble hMem

end
end EPI.NativeProjectedClosedJet
