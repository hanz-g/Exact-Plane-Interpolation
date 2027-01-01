import BiranIINativeGlobalAffineFrameMarkedEvaluation
import EPIActualNativeDenseFrame

/-! A fixed nonempty actual affine chart of an integral surface detects
the original global sections in any native line frame. The genuine
native coefficient map used by the closed jet evaluation is injective;
no abstract embedding of the original linear series into functions is
assumed. -/
namespace BiranII.NativeOriginalCollisionAffineCoefficient
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualNativeDenseFrame
open BiranII.NativeGlobalAffineFrameMarkedEvaluation BiranII.NativeClosedLineDiagram
open EPIPaperI.CriticalNativeUnitPullbackStructural
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_open_range_frame_to_affine_chart
    {A : Type u} [CommRing A]
    {Y : Scheme.{u}} (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (M : Y.Modules)
    (e : nativeUnit v.opensRange.toScheme ≅ M.restrict v.opensRange.ι) :
    Nonempty ((pullback v).obj M ≅ nativeUnit (Spec (CommRingCat.of A))) := by
  let U := v.opensRange
  let g : Spec (CommRingCat.of A) ⟶ U.toScheme := v.isoOpensRange.hom
  have hg : g ≫ U.ι = v := v.isoOpensRange_hom_ι
  exact ⟨(pullbackCongr hg.symm).app M ≪≫ ((pullbackComp g U.ι).app M).symm ≪≫
    (pullback g).mapIso (((restrictFunctorIsoPullback U.ι).app M).symm ≪≫ e.symm) ≪≫
      nativePullbackUnitIso g⟩

theorem actual_native_global_affine_frame_coefficient_injective
    (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec (CommRingCat.of k))]
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (hV : (v.opensRange : Set Y).Nonempty)
    (M : Y.Modules) (hM : HasNativeCofinalFrames M)
    (e : (pullback v).obj M ≅ nativeUnit (Spec (CommRingCat.of A))) :
    Function.Injective (nativeActualGlobalAffineFrameCoefficientMap k A v hv M e) := by
  let W : Y.Opens := v ''ᵁ (v ⁻¹ᵁ (⊤ : Y.Opens))
  let α := ((restrictAdjunction v).unit.app M).app ⊤
  let b := ((pushforward v).map ((restrictFunctorIsoPullback v).hom.app M)).app ⊤
  have hW : W = v.opensRange :=
    (v.image_preimage_eq_opensRange_inf ⊤).trans (inf_top_eq _)
  have hWN : (W : Set Y).Nonempty := hW.symm ▸ hV
  let P (U : Y.Opens) : Prop := ∀ hU : U ≤ ⊤,
    Function.Injective (M.presheaf.map (homOfLE hU).op)
  have hP : P (⊤ ⊓ W) := fun _ =>
    restriction_injective_to_dense_open M hM W ⊤ hWN
  have hRes := (show P W from (top_inf_eq W) ▸ hP) (v.image_preimage_le ⊤)
  let j : W ⟶ ⊤ := homOfLE (v.image_preimage_le ⊤)
  have hA : Function.Injective α := by
    rw [show α = M.presheaf.map j.op from restrictAdjunction_unit_app_app v M ⊤]
    exact hRes
  have hB : Function.Injective b := (ConcreteCategory.bijective_of_isIso b).injective
  have hUnit : (restrictAdjunction v).unit.app M ≫
      (pushforward v).map ((restrictFunctorIsoPullback v).hom.app M) =
      (pullbackPushforwardAdjunction v).unit.app M :=
    (restrictAdjunction v).unit_leftAdjointUniq_hom_app (pullbackPushforwardAdjunction v) M
  have hRead : (fun x => b (α x)) =
      (fun x : Γ(M,⊤) => (nativePushPullLineUnit v M).app ⊤ x) :=
    funext fun s => congrArg
      (fun q : M ⟶ (pushforward v).obj ((pullback v).obj M) => q.app ⊤ s) hUnit
  have hU : Function.Injective ((nativePushPullLineUnit v M).app ⊤) :=
    (congrArg Function.Injective hRead).mp (hB.comp hA)
  intro s t h
  apply hU
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).injective
  apply (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom).injective
  simpa only [actual_native_global_affine_frame_coefficient_apply] using h

end
end BiranII.NativeOriginalCollisionAffineCoefficient
