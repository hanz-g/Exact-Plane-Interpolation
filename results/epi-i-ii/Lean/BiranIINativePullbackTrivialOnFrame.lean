import EPIActualNativeFrameTransport
import EPIPaperICriticalNativeUnitPullbackStructural

/-! On the true image of a given frame the literal pullback line is
trivial. In particular this applies to the original rational marking,
whose scheme really is Spec k. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open EPIPaperI.CriticalNativeUnitPullbackStructural

namespace BiranII.NativePullbackTrivialOnFrame
universe u
set_option autoImplicit false
noncomputable section

def actual_native_pullback_trivial_on_frame
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (h : Set.range f ⊆ Set.range U.ι) (M : Y.Modules)
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι) :
    (pullback f).obj M ≅ SheafOfModules.unit X.ringCatSheaf := by
  let g : X ⟶ U.toScheme := IsOpenImmersion.lift U.ι f h
  have hg : g ≫ U.ι = f := IsOpenImmersion.lift_fac U.ι f h
  exact (pullbackCongr hg.symm).app M ≪≫ ((pullbackComp g U.ι).app M).symm ≪≫
    (pullback g).mapIso (((restrictFunctorIsoPullback U.ι).app M).symm ≪≫ e.symm) ≪≫
    nativePullbackUnitIso g

theorem actual_native_point_fibre_trivial
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Spec (CommRingCat.of k) ⟶ Y)
    (M : Y.Modules) (hM : HasNativeCofinalFrames M) :
    Nonempty ((pullback p).obj M ≅ SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf) := by
  let x : Spec (CommRingCat.of k) := (⊥ : PrimeSpectrum k)
  obtain ⟨U,_,hx,⟨e⟩⟩ := hM ⊤ (p x) (TopologicalSpace.Opens.mem_top _)
  have h : Set.range p ⊆ Set.range U.ι := by
    rintro _ ⟨y,rfl⟩
    have hy : y = x := Subsingleton.elim _ _
    exact ⟨⟨p y,hy.symm ▸ hx⟩,rfl⟩
  exact ⟨actual_native_pullback_trivial_on_frame p U h M e⟩

end
end BiranII.NativePullbackTrivialOnFrame
