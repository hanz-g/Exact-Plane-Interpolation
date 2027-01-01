import BiranIINativeRuledMarkedTowerStep

/-! Final exact original finite native ruled tower theorem. The indexed
root and the actual marked step are separately checked on the same
schema to avoid repeated dependent elaboration. -/
namespace BiranII.NativeRuledMarkedTower
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchIntegralRuling
open BiranII.NativeHirzebruchProjectivity BiranII.NativeHirzebruchCartierSection
open BiranII.NativeHirzebruchFibreEuler BiranII.NativeHirzebruchSectionEuler
open BiranII.NativeHirzebruchEulerPolynomial BiranII.NativeHirzebruchSectionHigher
open BiranII.NativeRuledTotalTransformEuler BiranII.JointOrdinary
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u


theorem actual_native_ruled_finite_marked_tower_euler
    {k : Type u} [Field k] {h : ℕ}
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    (hSS : let _ : (nativeHirzebruchSurface k h).Over (Spec (.of k)) :=
        ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
      Chow.classIntersectionNumber k (nativeHirzebruchSurface k h)
        (nativeHirzebruchSectionClass k h s hs) (nativeHirzebruchSectionClass k h s hs) = -(h:ℤ))
    {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {f : X ⟶ projectiveLine k} {r : ℕ}
    (T : NativeRuledTower k h X π f r) :
    ∃ (S F : LineBundleClass X) (E : Fin r → LineBundleClass X),
      NativeRuledTotalTransformRoster k h s hs T S F E ∧
      NativeRuledTotalEulerInput k h π S F E ∧
      f ≫ (projectiveLine k ↘ Spec (.of k)) = π ∧ IsDominant f ∧ Surjective f := by
  change NativeRuledMarkedTowerConclusion s hs T
  induction T with
  | base =>
      exact actual_native_ruled_marked_tower_base s hs hSS
  | @step Y π f r t T m hm distinct ih =>
      exact actual_native_ruled_marked_tower_step s hs (Y := Y) (π := π) (f := f)
        (r := r) (t := t) T m hm distinct ih

end
end BiranII.NativeRuledMarkedTower
