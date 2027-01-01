import BiranIINativeOriginalGeometricIdealFiniteDescent
import BiranIINativeOriginalClosedCurveFieldDescent

/-! Actual original Prop2.1 geometric generic curve finite descent.
Descend the given integral native closed subscheme to an integral
proper closed subscheme on ONE finite intermediate field, retain
the entire original ideal via exact native Cartier square and retain
dimension. No separate curve model or reduced replacement. -/
namespace BiranII.NativeOriginalGeometricCurveFiniteDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_geometric_curve_finite_descent
    (F K : Type u) [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of F))] [X.IsProjectiveOver F]
    (I : (pullback (X ↘ Spec (CommRingCat.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))).IdealSheafData) [IsIntegral I.subscheme] :
    let r := X ↘ Spec (CommRingCat.of F)
    let aK := Spec.map (CommRingCat.ofHom (algebraMap F K))
    let YK := pullback r aK
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      let aE := Spec.map (CommRingCat.ofHom (algebraMap F E))
      let aEK := Spec.map (CommRingCat.ofHom (algebraMap E K))
      let YE := pullback r aE
      ∃ (z : YK ⟶ YE) (J : YE.IdealSheafData),
        z ≫ pullback.fst r aE = pullback.fst r aK ∧
        IsPullback z (pullback.snd r aK) (pullback.snd r aE) aEK ∧
        J.comap z = I ∧ IsIntegral J.subscheme ∧
        topologicalKrullDim J.subscheme = topologicalKrullDim I.subscheme ∧
        IsProper (J.subschemeι ≫ pullback.snd r aE) := by
  intro r aK YK
  let _ : IsProper r := inferInstanceAs (IsProper (X ↘ Spec (CommRingCat.of F)))
  obtain ⟨E,hFin,z,J,hz,hPB,hJ⟩ :=
    BiranII.NativeOriginalGeometricIdealFiniteDescent.actual_native_original_geometric_ideal_finite_descent
      F K I
  let aE := Spec.map (CommRingCat.ofHom (algebraMap F E))
  let aEK := Spec.map (CommRingCat.ofHom (algebraMap E K))
  let YE := pullback r aE
  let pE : YE ⟶ Spec (CommRingCat.of E) := pullback.snd r aE
  let pK : YK ⟶ Spec (CommRingCat.of K) := pullback.snd r aK
  let _ : IsProper pE := inferInstanceAs (IsProper (pullback.snd r aE))
  let _ : LocallyOfFiniteType pE := inferInstanceAs (LocallyOfFiniteType (pullback.snd r aE))
  have hPB' : IsPullback z pK pE aEK := hPB
  obtain ⟨hInt,hDim⟩ :=
    BiranII.NativeOriginalClosedCurveFieldDescent.actual_native_original_closed_curve_field_descent
      E K pE pK z hPB' J I hJ.symm
  have hProper : IsProper (J.subschemeι ≫ pE) := inferInstance
  exact ⟨E,hFin,z,J,hz,hPB,hJ,hInt,hDim,hProper⟩

end
end BiranII.NativeOriginalGeometricCurveFiniteDescent
