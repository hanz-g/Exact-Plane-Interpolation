import BiranIINativeHirzebruchRootPicard
import BiranIINativeHirzebruchSectionCanonicalPairing
import BiranIINativeHirzebruchFibreCanonicalPairing
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear

/-! Actual canonical line class of the original Hirzebruch surface.
The actual Picard generators come from the original ruling chart and
Cartier excision. Adjunction on the original section and actual fibre
determines the two coordinates in that same Picard group. -/
namespace BiranII.NativeHirzebruchRootCanonicalClass
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchProjectivity
open BiranII.NativeHirzebruchIntegralRuling BiranII.NativeHirzebruchCartierSection
open BiranII.NativeHirzebruchSectionEuler BiranII.NativeHirzebruchFibreEuler
open BiranII.NativeHirzebruchRootPicard BiranII.NativeHirzebruchSectionCanonicalPairing
open BiranII.NativeHirzebruchFibreCanonicalPairing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_hirzebruch_root_canonical_class
    (k : Type u) [Field k] (h : ℕ)
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k)) :
    let X := nativeHirzebruchSurface k h
    let _ : X.Over (Spec (.of k)) := ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
    let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) :=
      (actual_native_hirzebruch_smooth_proper_ruling k h).2.2.1
    let S := nativeHirzebruchSectionClass k h s hs
    let F := nativeHirzebruchFibreClass k h
    classIntersectionNumber k X S S = -(h:ℤ) →
    mk (X.canonicalBundle k 2) = S^(-2:ℤ)*F^(-((h:ℤ)+2)) := by
  classical
  intro X ov sm S F hSS
  let _ : X.Over (Spec (.of k)) := ov
  let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := sm
  let _ : X.IsProjectiveOver k := actual_native_hirzebruch_projective k h
  let _ : IsIntegral X := (actual_native_hirzebruch_integral_ruling k h).1
  have hGeom := actual_native_hirzebruch_factorial_dimension k h
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hGeom.1
  have hDim : topologicalKrullDim X ≤ 2 := hGeom.2.le
  let K := mk (X.canonicalBundle k 2)
  obtain ⟨a,b,hK⟩ := actual_native_hirzebruch_root_picard_generator k h s hs K
  change K = S^a * F^b at hK
  have hSF : classIntersectionNumber k X S F = 1 :=
    (actual_native_hirzebruch_section_fibre_euler k h s hs).1
  have hFF : classIntersectionNumber k X F F = 0 :=
    (actual_native_hirzebruch_section_fibre_euler k h s hs).2.1
  have hFS : classIntersectionNumber k X F S = 1 :=
    (classIntersectionNumber_comm F S).trans hSF
  have hFK : classIntersectionNumber k X F K = -2 :=
    actual_native_hirzebruch_fibre_canonical_pairing k h s hs
  have hSK : classIntersectionNumber k X S K = (h:ℤ)-2 :=
    actual_native_hirzebruch_section_canonical_pairing k h s hs hSS
  rw [hK] at hFK hSK
  simp only [classIntersectionNumber_mul_right k hDim,classIntersectionNumber_zpow_right k hDim,
    hFS,hFF,mul_one,mul_zero,add_zero] at hFK
  have ha : a = -2 := hFK
  simp only [classIntersectionNumber_mul_right k hDim,classIntersectionNumber_zpow_right k hDim,
    hSS,hSF,ha,mul_one] at hSK
  have hb : b = -((h:ℤ)+2) := by omega
  change K = S^(-2:ℤ)*F^(-((h:ℤ)+2))
  rw [hK,ha,hb]

end
end BiranII.NativeHirzebruchRootCanonicalClass
