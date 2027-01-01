import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic

/-! Original II Prop2.1: along the actual finite geometric generic
curve descent, keep the exact closed ideal J.comap g=I. The native
scheme-theoretic base-change square of these same closed schemes
preserves the degree of every actual line-bundle class on the
intermediate original surface, not merely a chosen test class.
This compares the given original geometric generic curve to the
actual chosen finite-field curve, with all original labels. -/
namespace BiranII.NativeOriginalClosedCurveFieldDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_closed_curve_field_degree
    (E K : Type u) [Field E] [Field K] [Algebra E K]
    {Y Z : Scheme.{u}} (pY : Y ⟶ Spec (CommRingCat.of E)) [IsProper pY]
    (pZ : Z ⟶ Spec (CommRingCat.of K)) (g : Z ⟶ Y)
    (H : IsPullback g pZ pY (Spec.map (CommRingCat.ofHom (algebraMap E K))))
    (J : Y.IdealSheafData) (I : Z.IdealSheafData) (hI : I = J.comap g) :
    letI : J.subscheme.Over (Spec (CommRingCat.of E)) := ⟨J.subschemeι ≫ pY⟩
    letI : I.subscheme.Over (Spec (CommRingCat.of K)) := ⟨I.subschemeι ≫ pZ⟩
    ∀ A : LineBundleClass Y,
      intersectionNumber K (I.subschemeι ≫ g) A = intersectionNumber E J.subschemeι A := by
  let fY := J.subschemeι ≫ pY
  let fZ := I.subschemeι ≫ pZ
  let _ : J.subscheme.Over (Spec (CommRingCat.of E)) := ⟨fY⟩
  let _ : I.subscheme.Over (Spec (CommRingCat.of K)) := ⟨fZ⟩
  let _ : IsProper fY := inferInstanceAs (IsProper (J.subschemeι ≫ pY))
  let _ : CompactSpace J.subscheme := QuasiCompact.compactSpace_of_compactSpace fY
  let _ : QuasiSeparatedSpace J.subscheme := quasiSeparatedSpace_of_quasiSeparated fY
  let v : I.subscheme ⟶ J.subscheme := subschemeMap I J g (hI ▸ J.le_map_comap g)
  have H' : IsPullback v fZ fY (Spec.map (CommRingCat.ofHom (algebraMap E K))) :=
    isPullback_subschemeMap_of_eq hI H
  have hv : v ≫ J.subschemeι = I.subschemeι ≫ g :=
    subschemeMap_subschemeι I J g (hI ▸ J.le_map_comap g)
  intro A
  calc
    _ = eulerDegree K (LineBundleClass.pullback (I.subschemeι ≫ g) A) := rfl
    _ = eulerDegree K (LineBundleClass.pullback v (LineBundleClass.pullback J.subschemeι A)) :=
      congrArg (eulerDegree K) ((LineBundleClass.pullback_comp v J.subschemeι A).trans
        (congrArg (fun f : I.subscheme ⟶ Y => LineBundleClass.pullback f A) hv)).symm
    _ = eulerDegree E (LineBundleClass.pullback J.subschemeι A) :=
      LineBundleClass.eulerDegree_pullback H' (LineBundleClass.pullback J.subschemeι A)
    _ = _ := rfl

end
end BiranII.NativeOriginalClosedCurveFieldDegree
