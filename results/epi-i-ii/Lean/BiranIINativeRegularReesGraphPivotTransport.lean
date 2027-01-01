import BiranIINativeReesRegularRatioValue
import BiranIIOriginalFirstReesGraphTauLift

/-! The literal regular-center graph lift on the original affine Rees
chart, parameterized by its named degree-one pivot solely to transport
a proven equality of original coordinate elements. -/
namespace BiranII.NativeRegularReesGraphPivotTransport
open AlgebraicGeometry CategoryTheory HomogeneousLocalization reesAlgebra
open BiranII.OriginalFirstNativeReesOverlapRatios BiranII.NativeReesRegularRatioValue
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeRegularReesGraphLift
    {S R : Type u} [CommRing S] [CommRing R]
    (g : S →+* R) (J : Ideal S) (a : S) (ha : a ∈ J)
    (hJ : J.map g = Ideal.span ({g a} : Set R)) (hr : IsLeftRegular (g a)) :
    let _ : Algebra S R := g.toAlgebra
    Away (grade J) (monomialDegreeOne ha) →ₐ[S] R := by
  let _ : Algebra S R := g.toAlgebra
  have hle : J.map (algebraMap S R) ≤ Ideal.span ({algebraMap S R a} : Set R) := by
    change J.map g ≤ Ideal.span ({g a} : Set R)
    exact hJ.le
  have hs : IsLeftRegular (algebraMap S R a) := hr
  let e := Ideal.affineBlowupLift J a (Localization.Away a) hle hs
  exact e.comp (awayEquivAffineBlowup (Localization.Away a) ha).toAlgHom

def nativeRegularReesGraphArrow
    {S R : Type u} [CommRing S] [CommRing R]
    (g : S →+* R) (J : Ideal S) (a : S) (ha : a ∈ J)
    (hJ : J.map g = Ideal.span ({g a} : Set R)) (hr : IsLeftRegular (g a)) :
    Spec (CommRingCat.of R) ⟶ Proj (grade J) :=
  let _ : Algebra S R := g.toAlgebra
  Spec.map (CommRingCat.ofHom (nativeRegularReesGraphLift g J a ha hJ hr).toRingHom) ≫
      Proj.awayι (grade J) (monomialDegreeOne ha) (monomialDegreeOne_mem_grade ha) Nat.one_pos

theorem actual_native_regular_rees_graph_pivot_transport
    {S R : Type u} [CommRing S] [CommRing R]
    (g : S →+* R) (J : Ideal S) {a b : S} (hab : a = b)
    (ha : a ∈ J) (hb : b ∈ J)
    (hJ : J.map g = Ideal.span ({g a} : Set R)) (hJ' : J.map g = Ideal.span ({g b} : Set R))
    (hr : IsLeftRegular (g a)) (hr' : IsLeftRegular (g b)) :
    nativeRegularReesGraphArrow g J a ha hJ hr = nativeRegularReesGraphArrow g J b hb hJ' hr' := by
  subst b
  rfl

theorem actual_native_regular_rees_graph_lift_ratio
    {S R : Type u} [CommRing S] [CommRing R]
    (g : S →+* R) (J : Ideal S) (a b : S) (ha : a ∈ J) (hb : b ∈ J)
    (hJ : J.map g = Ideal.span ({g a} : Set R)) (hr : IsLeftRegular (g a))
    (z : R) (hz : g b = g a * z) :
    let _ : Algebra S R := g.toAlgebra
    nativeRegularReesGraphLift g J a ha hJ hr (firstNativeReesRatio J ha hb) = z := by
  intro alg
  let _ : Algebra S R := alg
  exact actual_native_rees_regular_ratio_value J ha hb (nativeRegularReesGraphLift g J a ha hJ hr)
    hr z hz

end
end BiranII.NativeRegularReesGraphPivotTransport
