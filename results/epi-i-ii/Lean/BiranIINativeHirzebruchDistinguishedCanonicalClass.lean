import BiranIINativeHirzebruchNegativeSectionSquare
import BiranIINativeHirzebruchRootCanonicalClass

/-! The actual canonical class of the original native Hirzebruch
surface with its distinguished negative quotient section. Both
the actual section and its square are constructed/proved; neither
is an extra input. The existing genuine adjunction/Picard equality
therefore applies to these same line bundles. -/
namespace BiranII.NativeHirzebruchDistinguishedCanonicalClass
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchFibreEuler
open BiranII.NativeHirzebruchSectionEuler BiranII.NativeHirzebruchNegativeSection
open BiranII.NativeHirzebruchNegativeSectionSquare BiranII.NativeHirzebruchRootCanonicalClass
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_hirzebruch_distinguished_canonical_class
    (k : Type u) [Field k] (h : ℕ) :
    let X := nativeHirzebruchSurface k h
    let _ : X.Over (Spec (.of k)) :=
      ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
    let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) :=
      (actual_native_hirzebruch_smooth_proper_ruling k h).2.2.1
    let s := nativeHirzebruchNegativeSection k h
    let hs := (actual_native_hirzebruch_negative_quotient_section k h).1
    let S := nativeHirzebruchSectionClass k h s hs
    let F := nativeHirzebruchFibreClass k h
    classIntersectionNumber k X S S = -(h : ℤ) ∧
      mk (X.canonicalBundle k 2) = S^(-2 : ℤ) * F^(-((h : ℤ)+2)) := by
  intro X ov sm s hs S F
  let _ : X.Over (Spec (.of k)) := ov
  let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := sm
  have hSS : classIntersectionNumber k X S S = -(h : ℤ) :=
    (actual_native_hirzebruch_negative_section_square k h).2
  exact ⟨hSS,actual_native_hirzebruch_root_canonical_class k h s hs hSS⟩

end
end BiranII.NativeHirzebruchDistinguishedCanonicalClass
