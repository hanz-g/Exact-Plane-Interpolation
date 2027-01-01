import EPIActualClosedBoundaryOpenPullback
import EPIActualClosedBoundaryCoordinateReadback
import EPIActualNativeNamedDualTensorIso

/-! A genuine closed scheme union detects sections of a line module.
No conclusion is inferred from a mere union of topological supports. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CategoryTheory.Limits (comp_zero zero_comp)
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry

namespace EPI.ActualClosedBoundary
universe u
variable {X₁ X₂ Y : Scheme.{u}}

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem framedScalar_mem_actual_closedKer {X : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] {A B : Y.Modules} (a : A ⟶ B) (hf : (pullback f).map a = 0)
    (V : Y.Opens) (e : O V.toScheme ≅ B.restrict V.ι) (q : O V.toScheme ⟶ A.restrict V.ι) :
    let ψ := (q ≫ (restrictFunctor V.ι).map a) ≫ e.inv
    V.topIso.hom ((O V.toScheme).unitHomEquivTop ψ) ∈ f.ker.sections V := by
  let g := morphismRestrict f V
  let aV := (restrictFunctor V.ι).map a
  let ψ : O V.toScheme ⟶ O V.toScheme := (q ≫ aV) ≫ e.inv
  have haV : (pullback g).map aV = 0 := pullback_restrict_map_eq_zero f V a hf
  have hψ : (pullback g).map ψ = 0 := by
    change (pullback g).map ((q ≫ aV) ≫ e.inv) = 0
    simp only [Functor.map_comp, haV, comp_zero, zero_comp]
  let r₀ : Γ(V.toScheme,⊤) := (O V.toScheme).unitHomEquivTop ψ
  let r : Γ(Y,V) := V.topIso.hom r₀
  have hr : V.topIso.inv r = r₀ := V.topIso.hom_inv_id_apply r₀
  exact (f.mem_ker_sections_iff).2 (ambient_scalar_zero_of_restrictTop_zero f V r
    ((congrArg (fun z : Γ(V.toScheme,⊤) => g.appTop z) hr).trans
      (pullback_unit_end_value_zero g ψ hψ)))

private theorem framedValue_eq_zero_of_two_closed_pullbacks
    (i₁ : X₁ ⟶ Y) (i₂ : X₂ ⟶ Y) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (hCover : i₁.ker ⊓ i₂.ker = ⊥) {A B : Y.Modules} (a : A ⟶ B)
    (ha₁ : (pullback i₁).map a = 0) (ha₂ : (pullback i₂).map a = 0)
    (V : Y.Opens) (e : O V.toScheme ≅ B.restrict V.ι) (s : Γ(A,V)) :
    a.app V s = 0 := by
  let S := V.toScheme
  let AR : S.Modules := A.restrict V.ι
  let BR : S.Modules := B.restrict V.ι
  let aV : AR ⟶ BR := (restrictFunctor V.ι).map a
  let s₀ : Γ(AR,⊤) := (nativeOpenTopLinearEquiv A V).symm s
  let q : O S ⟶ AR := AR.unitHomEquivTop.symm s₀
  let ψ : O S ⟶ O S := (q ≫ aV) ≫ e.inv
  let r₀ : Γ(S,⊤) := (O S).unitHomEquivTop ψ
  let r : Γ(Y,V) := V.topIso.hom r₀
  have hr₁ : r ∈ i₁.ker.sections V := framedScalar_mem_actual_closedKer i₁ a ha₁ V e q
  have hr₂ : r ∈ i₂.ker.sections V := framedScalar_mem_actual_closedKer i₂ a ha₂ V e q
  have hr : r ∈ (i₁.ker ⊓ i₂.ker).sections V := by
    rw [Scheme.IdealSheafData.sections_inf]
    exact ⟨hr₁,hr₂⟩
  rw [hCover, Scheme.IdealSheafData.sections_bot] at hr
  have hr₀ : r₀ = 0 := (ConcreteCategory.bijective_of_isIso V.topIso.hom).injective
    ((Ideal.mem_bot.mp hr).trans V.topIso.hom.hom.map_zero.symm)
  have hψ : ψ = 0 := (O S).unitHomEquivTop.injective
    (hr₀.trans (unitHomEquivTop_zero (O S)).symm)
  let _ : IsIso e.inv := Iso.isIso_hom e.symm
  have hq : q ≫ aV = (0 : O S ⟶ BR) := (cancel_mono e.inv).1
    (hψ.trans (zero_comp (f := e.inv)).symm)
  have hv : Scheme.Modules.Hom.app (X := S) aV ⊤ s₀ = 0 := by
    rw [← AR.unitHomEquivTop.apply_symm_apply s₀]
    exact (unitHomEquivTop_comp AR q aV).symm.trans
      ((congrArg BR.unitHomEquivTop hq).trans (unitHomEquivTop_zero BR))
  have hnat := nativeOpenTopLinearEquiv_natural a V s₀
  rw [(nativeOpenTopLinearEquiv A V).apply_symm_apply s] at hnat
  exact hnat.symm.trans ((congrArg (nativeOpenTopLinearEquiv B V) hv).trans
    (nativeOpenTopLinearEquiv B V).map_zero)

/-- The actual two closed pullbacks jointly detect a native morphism,
provided the defining ideals intersect in zero and the target is a
genuinely locally free rank-one module on this same scheme. -/
theorem native_hom_eq_zero_of_pullbacks_on_closed_union
    (i₁ : X₁ ⟶ Y) (i₂ : X₂ ⟶ Y) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (hCover : i₁.ker ⊓ i₂.ker = ⊥) {A B : Y.Modules} (hB : HasNativeCofinalFrames B)
    (a : A ⟶ B) (ha₁ : (pullback i₁).map a = 0) (ha₂ : (pullback i₂).map a = 0) :
    a = 0 := by
  classical
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext _ _
  intro s
  change a.app U s = 0
  choose V hVU hxV he using fun x : U => hB U x.val x.property
  let i (x : U) : V x ⟶ U := homOfLE (hVU x)
  have hc : U ≤ ⨆ x : U, V x := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩
  let S : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) := ⟨B.presheaf,B.isSheaf⟩
  apply S.eq_of_locally_eq' V U i hc
  intro x
  obtain ⟨e⟩ := he x
  have hnat := ConcreteCategory.congr_hom (a.mapPresheaf.naturality (i x).op) s
  have hz := framedValue_eq_zero_of_two_closed_pullbacks i₁ i₂ hCover a ha₁ ha₂ (V x) e
    (A.presheaf.map (i x).op s)
  exact hnat.symm.trans (hz.trans (map_zero (B.presheaf.map (i x).op).hom).symm)

end EPI.ActualClosedBoundary
