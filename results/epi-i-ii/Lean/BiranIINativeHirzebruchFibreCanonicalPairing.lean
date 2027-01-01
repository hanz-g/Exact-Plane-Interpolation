import BiranIINativeHirzebruchRationalFibre
import BiranIINativeHirzebruchSectionEuler
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Adjunction

/-! Actual canonical determinant pairing with the literal native ruling
fibre. Its zero fibre is the actual Cartier projective line over k.
Adjunction and the already proved native F²=0 give K·F=-2.
No Picard generation, canonical-coordinate equality or upper vanishing
is assumed. -/
namespace BiranII.NativeHirzebruchFibreCanonicalPairing
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchProjectivity
open BiranII.NativeHirzebruchIntegralRuling BiranII.NativeHirzebruchFibreEuler
open BiranII.NativeHirzebruchRationalFibre BiranII.NativeProjectiveLineRulingFibres
open BiranII.NativeHirzebruchSectionEuler
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_hirzebruch_fibre_canonical_pairing
    (k : Type u) [Field k] (h : ℕ)
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k)) :
    let X := nativeHirzebruchSurface k h
    let _ : X.Over (Spec (.of k)) := ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
    let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) :=
      (actual_native_hirzebruch_smooth_proper_ruling k h).2.2.1
    classIntersectionNumber k X (nativeHirzebruchFibreClass k h)
      (mk (X.canonicalBundle k 2)) = -2 := by
  classical
  intro X ov sm
  let _ : X.Over (Spec (.of k)) := ov
  let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := sm
  let _ : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
  let _ : X.IsProjectiveOver k := actual_native_hirzebruch_projective k h
  let _ : IsIntegral X := (actual_native_hirzebruch_integral_ruling k h).1
  let P := projectiveLine k
  let π : X ⟶ P := nativeHirzebruchRuling k h
  let p : P ⟶ Spec (.of k) := P ↘ Spec (.of k)
  let m := nativeRulingZeroSection k
  let I := m.ker.comap π
  obtain ⟨hI,e,_hP,hOver,hClass⟩ := actual_native_hirzebruch_rational_fibre k h
  have hO : e.hom ≫ (I.subschemeι ≫ (π ≫ p)) = p := hOver
  have hT : e.inv ≫ p = (I.subscheme ↘ Spec (.of k)) := by
    change e.inv ≫ p = I.subschemeι ≫ (π ≫ p)
    calc
      e.inv ≫ p = e.inv ≫ (e.hom ≫ (I.subschemeι ≫ (π ≫ p))) :=
        congrArg (fun t : P ⟶ Spec (.of k) => e.inv ≫ t) hO.symm
      _ = I.subschemeι ≫ (π ≫ p) := Iso.inv_hom_id_assoc e _
  let _ : e.inv.IsOver (Spec (.of k)) := ⟨hT⟩
  let _ : e.symm.hom.IsOver (Spec (.of k)) := ⟨hT⟩
  let _ : SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of k)) :=
    e.symm.smoothOfRelativeDimension_one_of_projectiveLine
  let _ : GeometricallyConnected (I.subscheme ↘ Spec (.of k)) :=
    e.symm.geometricallyConnected_of_projectiveLine
  let _ : I.subscheme.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  let _ : Module.Finite k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProjectiveOver k (InvertibleSheaf.trivial I.subscheme).obj 1
  have hGenus : I.subscheme.genus k = 0 :=
    (genus_eq_of_isIso (k := k) e.inv).trans (projectiveLine.genus_eq_zero k)
  let ω := FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials k X)
  have hω : mk (X.canonicalBundle k 2) = mk ω := by
    apply mk_eq_mk_iff.mpr
    exact ⟨differentialFormsIsoDet k X 2⟩
  let F := nativeHirzebruchFibreClass k h
  have hFF : classIntersectionNumber k X F F = 0 :=
    (actual_native_hirzebruch_section_fibre_euler k h s hs).2.1
  have hAdj := hI.two_mul_genus_sub_two_eq_classIntersectionNumber (k := k)
  change 2*(I.subscheme.genus k:ℤ)-2 =
    classIntersectionNumber k X (mk hI.toInvertibleSheaf)⁻¹ (mk hI.toInvertibleSheaf)⁻¹ +
      classIntersectionNumber k X (mk hI.toInvertibleSheaf)⁻¹ (mk ω) at hAdj
  rw [hClass,hFF,hGenus] at hAdj
  rw [hω]
  omega

end
end BiranII.NativeHirzebruchFibreCanonicalPairing
