import BiranIINativeHirzebruchSectionEuler
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Adjunction

/-! Actual canonical determinant pairing with the supplied original
section of the literal Hirzebruch ruling. The curve is its actual
Cartier kernel, isomorphic over k to the projective line. The printed
self-intersection hypothesis gives K·S = h-2 by genuine adjunction.
No generation of Picard, global canonical-coordinate identification or
vanishing is assumed. -/
namespace BiranII.NativeHirzebruchSectionCanonicalPairing
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchProjectivity
open BiranII.NativeHirzebruchIntegralRuling BiranII.NativeHirzebruchCartierSection
open BiranII.NativeHirzebruchSectionEuler
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_hirzebruch_section_canonical_pairing
    (k : Type u) [Field k] (h : ℕ)
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k)) :
    let X := nativeHirzebruchSurface k h
    let _ : X.Over (Spec (.of k)) := ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
    let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) :=
      (actual_native_hirzebruch_smooth_proper_ruling k h).2.2.1
    let S := nativeHirzebruchSectionClass k h s hs
    classIntersectionNumber k X S S = -(h:ℤ) →
    classIntersectionNumber k X S (mk (X.canonicalBundle k 2)) = (h:ℤ)-2 := by
  classical
  intro X ov sm S hSS
  let _ : X.Over (Spec (.of k)) := ov
  let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := sm
  let _ : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
  let _ : X.IsProjectiveOver k := actual_native_hirzebruch_projective k h
  let _ : IsIntegral X := (actual_native_hirzebruch_integral_ruling k h).1
  let P := projectiveLine k
  let π : X ⟶ P := nativeHirzebruchRuling k h
  let p : P ⟶ Spec (.of k) := P ↘ Spec (.of k)
  have hCart := actual_native_hirzebruch_section_cartier k h s hs
  let _ : IsClosedImmersion s := hCart.1
  let I := s.ker
  let hI : I.IsEffectiveCartier := hCart.2.1
  let t : I.subscheme ⟶ P := I.subschemeι ≫ π
  let _ : IsIso t := hCart.2.2
  let _ : t.IsOver (Spec (.of k)) := ⟨Category.assoc I.subschemeι π p⟩
  let e : I.subscheme ≅ P := asIso t
  let _ : e.hom.IsOver (Spec (.of k)) := inferInstanceAs (t.IsOver (Spec (.of k)))
  let _ : SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of k)) :=
    e.smoothOfRelativeDimension_one_of_projectiveLine
  let _ : GeometricallyConnected (I.subscheme ↘ Spec (.of k)) :=
    e.geometricallyConnected_of_projectiveLine
  let _ : I.subscheme.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  let _ : Module.Finite k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProjectiveOver k (InvertibleSheaf.trivial I.subscheme).obj 1
  have hGenus : I.subscheme.genus k = 0 :=
    (genus_eq_of_isIso (k := k) t).trans (projectiveLine.genus_eq_zero k)
  let ω := FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials k X)
  have hω : mk (X.canonicalBundle k 2) = mk ω := by
    apply mk_eq_mk_iff.mpr
    exact ⟨differentialFormsIsoDet k X 2⟩
  have hAdj := hI.two_mul_genus_sub_two_eq_classIntersectionNumber (k := k)
  change 2*(I.subscheme.genus k:ℤ)-2 =
    classIntersectionNumber k X S S + classIntersectionNumber k X S (mk ω) at hAdj
  rw [hGenus,hSS] at hAdj
  rw [hω]
  omega

end
end BiranII.NativeHirzebruchSectionCanonicalPairing
