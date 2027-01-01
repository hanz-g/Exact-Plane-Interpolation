import BiranIINativeHirzebruchIntegralRuling
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-! The actual native Hirzebruch surface is a factorial surface,
and any original section of its actual ruling is the genuine
Cartier divisor with its own closed-scheme kernel. These are the
native geometric carriers for the printed S² = -h hypothesis:
that intersection value itself is not assumed or claimed here. -/
namespace BiranII.NativeHirzebruchCartierSection
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchIntegralRuling
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_hirzebruch_factorial_dimension
    (k : Type u) [Field k] (h : ℕ) :
    (∀ x : nativeHirzebruchSurface k h,
      UniqueFactorizationMonoid ((nativeHirzebruchSurface k h).presheaf.stalk x)) ∧
      topologicalKrullDim (nativeHirzebruchSurface k h) = 2 := by
  let X := nativeHirzebruchSurface k h
  let g : X ⟶ Spec (.of k) :=
    nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))
  let _ : IsIntegral X := (actual_native_hirzebruch_integral_ruling k h).1
  let _ : SmoothOfRelativeDimension 2 g :=
    (actual_native_hirzebruch_smooth_proper_ruling k h).2.2.1
  let _ : Smooth g := SmoothOfRelativeDimension.smooth 2 g
  change (∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) ∧ topologicalKrullDim X = 2
  refine ⟨?_,topologicalKrullDim_eq_of_smoothOfRelativeDimension g (n := 2)⟩
  intro x
  let _ := isRegularLocalRing_stalk_of_smooth g x
  infer_instance

theorem actual_native_hirzebruch_section_cartier
    (k : Type u) [Field k] (h : ℕ)
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k)) :
    IsClosedImmersion s ∧ s.ker.IsEffectiveCartier ∧
      IsIso (s.ker.subschemeι ≫ nativeHirzebruchRuling k h) := by
  let π := nativeHirzebruchRuling k h
  have hπ := actual_native_hirzebruch_smooth_proper_ruling k h
  let _ : SmoothOfRelativeDimension 1 π := hπ.1
  let _ : IsProper π := hπ.2.1
  let _ : IsSeparated π := inferInstance
  change IsClosedImmersion s ∧ s.ker.IsEffectiveCartier ∧ IsIso (s.ker.subschemeι ≫ π)
  have hsπ : s ≫ π = 𝟙 (projectiveLine k) := hs
  let _ : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hsπ
  have hS : s.ker.IsRelativeEffectiveCartier π :=
    Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (f := π) s hsπ
  exact ⟨inferInstance,hS.isEffectiveCartier,s.isIso_ker_subschemeι_comp hsπ⟩

end
end BiranII.NativeHirzebruchCartierSection
