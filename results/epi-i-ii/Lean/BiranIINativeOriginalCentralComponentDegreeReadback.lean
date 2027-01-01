import BiranIINativeOriginalCentralCurveFactorsComponent
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic

/-! Original II Prop2.1 central curve contribution through the
actual original finite component union: for the actual closed
curve over the extension trait's closed field K, read its degrees
over the original central field k via the very same field iso.
For every original marked component containing the generic point,
the native closed-curve factorization preserves every actual line
intersection with its original restriction. In particular,
attaching-line contributions are independent of the component used.
No nef hypothesis or positivity of the actual curve is assumed. -/
namespace BiranII.NativeOriginalCentralComponentDegreeReadback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_original_central_component_degree_readback
    (k K : Type u) [Field k] [Field K] (e : k ≃+* K)
    {X V : Scheme.{u}} [IsIntegral V]
    (p : V ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (f : V ⟶ X) [IsClosedImmersion f]
    {ι : Type w} [Finite ι] (I : ι → X.IdealSheafData)
    (hUnion : (⨅ i, I i) = ⊥) :
    letI : V.Over (Spec (CommRingCat.of K)) := ⟨p⟩
    letI : V.Over (Spec (CommRingCat.of k)) := ⟨p ≫ Spec.map (CommRingCat.ofHom e.toRingHom)⟩
    (∃ i, f (genericPoint V) ∈ (I i).support) ∧
      ∀ i, f (genericPoint V) ∈ (I i).support →
        ∃ j : V ⟶ (I i).subscheme,
          IsClosedImmersion j ∧ j ≫ (I i).subschemeι = f ∧
          ∀ A : LineBundleClass X,
            intersectionNumber K f A =
              intersectionNumber k j (LineBundleClass.pullback (I i).subschemeι A) := by
  let a := Spec.map (CommRingCat.ofHom e.toRingHom)
  let _ : Algebra k K := e.toRingHom.toAlgebra
  let _ : V.Over (Spec (CommRingCat.of K)) := ⟨p⟩
  let _ : V.Over (Spec (CommRingCat.of k)) := ⟨p ≫ a⟩
  let _ : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace p
  let _ : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated p
  let _ : IsIso a := inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso e).hom))
  let _ : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k K))) := inferInstanceAs (IsIso a)
  have H : IsPullback (𝟙 V) (V ↘ Spec (CommRingCat.of K))
      (V ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    IsPullback.of_horiz_isIso ⟨Category.id_comp (p ≫ a)⟩
  have hDeg (A : LineBundleClass V) : eulerDegree K A = eulerDegree k A := by
    have h := LineBundleClass.eulerDegree_pullback H A
    rw [LineBundleClass.pullback_id] at h
    exact h
  obtain ⟨hFound,hFactor⟩ :=
    BiranII.NativeOriginalCentralCurveFactorsComponent.actual_native_original_central_curve_factors_component
      f I hUnion
  refine ⟨hFound,fun i hi => ?_⟩
  obtain ⟨j,hjClosed,hj⟩ := hFactor i hi
  refine ⟨j,hjClosed,hj,fun A => ?_⟩
  calc
    _ = eulerDegree K (LineBundleClass.pullback f A) := rfl
    _ = eulerDegree k (LineBundleClass.pullback f A) :=
      hDeg (LineBundleClass.pullback f A)
    _ = _ := by
      rw [intersectionNumber_def,LineBundleClass.pullback_comp,hj]

end
end BiranII.NativeOriginalCentralComponentDegreeReadback
