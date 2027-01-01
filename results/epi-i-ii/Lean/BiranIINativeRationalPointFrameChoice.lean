import BiranIINativePullbackTrivialOnFrame

/-! Given the actual native cofinal frames of the original line D₀,
choose its frame open and factor the ORIGINAL rational marking through
it. This discharges the exact separate U₀,p₀,e₀ inputs of local rank/Gamma
for all original i without changing the already chosen E,V,α. -/
namespace BiranII.NativeRationalPointFrameChoice
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_rational_point_frame_choice
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Spec (CommRingCat.of k) ⟶ Y)
    (M : Y.Modules) (hM : HasNativeCofinalFrames M) :
    ∃ (U : Y.Opens) (p₀ : Spec (CommRingCat.of k) ⟶ U.toScheme),
      p₀ ≫ U.ι = p ∧
      Nonempty ((pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) := by
  let x : Spec (CommRingCat.of k) := (⊥ : PrimeSpectrum k)
  obtain ⟨U,_,hx,⟨e⟩⟩ := hM ⊤ (p x) (TopologicalSpace.Opens.mem_top _)
  have h : Set.range p ⊆ Set.range U.ι := by
    rintro _ ⟨y,rfl⟩
    have hy : y = x := Subsingleton.elim _ _
    exact ⟨⟨p y,hy.symm ▸ hx⟩,rfl⟩
  let p₀ := IsOpenImmersion.lift U.ι p h
  exact ⟨U,p₀,IsOpenImmersion.lift_fac _ _ _,
    ⟨((restrictFunctorIsoPullback U.ι).app M).symm ≪≫ e.symm⟩⟩

theorem actual_native_rational_roster_frame_choice
    {k : Type u} [Field k] {Y : Scheme.{u}} {ι : Type v}
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (M : Y.Modules) (hM : HasNativeCofinalFrames M) :
    ∀ i, ∃ (U : Y.Opens) (p₀ : Spec (CommRingCat.of k) ⟶ U.toScheme),
      p₀ ≫ U.ι = p i ∧
      Nonempty ((pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :=
  fun i => actual_native_rational_point_frame_choice (p i) M hM

end
end BiranII.NativeRationalPointFrameChoice
