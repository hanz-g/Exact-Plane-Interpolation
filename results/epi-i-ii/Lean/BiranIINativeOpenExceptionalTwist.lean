import BiranIINativeExceptionalRegularPrincipalAtlas
import BiranIIOriginalFirstNativeExceptionalTwistPowerIso

/-! An actual regular ideal on the image of an open immersion need not
be regular elsewhere. The genuine native pullback ideal comparison uses
only the source atlas. This gives the old marked Rees twisting module
on the actual chart, without any global auxiliary line model. -/
namespace BiranII.NativeOpenExceptionalTwist
open AlgebraicGeometry CategoryTheory TopologicalSpace reesAlgebra
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativeRegularIdealPullback
open BiranII.NativeExceptionalRegularPrincipalAtlas
open BiranII.OriginalFirstNativeExceptionalIdealSheaf BiranII.OriginalFirstNativeExceptionalTwistPowerIso
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_open_pullback_regular_ideal_iso
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (I : Y.IdealSheafData) (hR : RegularPrincipalAroundEveryPoint (I.comap f)) :
    ∃ e : (pullback f).obj I.sheaf ≅ (I.comap f).sheaf,
      e.hom ≫ (I.comap f).sheafι = nativePulledIncludedIdeal f I := by
  apply exists_native_pullback_regular_ideal_iso f I
  intro T x
  obtain ⟨W,hW,c,hc,hC⟩ := hR x.val
  obtain ⟨U,hu,a,ha,hI⟩ :=
    regular_principal_around_image_of_open_immersion f I W x.val hW c hc hC
  let Q := T ⊓ (f ⁻¹ᵁ U.val)
  let y : Q := ⟨x.val,⟨x.property,(Scheme.Hom.mem_preimage f).mpr hu⟩⟩
  obtain ⟨V,hVQ,hV,b,hb,hbI⟩ := cofinal_regular_ideal_members (I.comap f) hR y
  exact ⟨U,V,hVQ.trans inf_le_left,hV,hVQ.trans inf_le_right,a,b,ha,hI,hb,hbI⟩

theorem actual_native_open_exceptional_power_twist
    {A : Type u} [CommRing A] {X : Scheme.{u}} (J : Ideal A)
    {ι : Type w} (x : ι → A) (hx : ∀ a, x a ∈ J) (hJ : Ideal.span (Set.range x) = J)
    (l : Proj (grade J) ⟶ X) [IsOpenImmersion l]
    (H : X.IdealSheafData) (n : ℕ)
    (hH : H.comap l = firstNativeExceptionalIdealSheaf J ^ n) :
    Nonempty ((pullback l).obj H.sheaf ≅ Proj.twistingSheaf (grade J) (n : ℤ)) := by
  have hR : RegularPrincipalAroundEveryPoint (H.comap l) := by
    rw [hH]
    exact native_exceptional_power_regular_principal_atlas J x hx hJ n
  obtain ⟨e,_he⟩ := actual_native_open_pullback_regular_ideal_iso l H hR
  let eH : (H.comap l).sheaf ≅ (firstNativeExceptionalIdealSheaf J ^ n).sheaf :=
    eqToIso (congrArg (fun D : (Proj (grade J)).IdealSheafData => D.sheaf) hH)
  exact ⟨e ≪≫ eH ≪≫ (originalFirstNativeExceptionalTwistPowerIso J x hx hJ n).symm⟩
end
end BiranII.NativeOpenExceptionalTwist
