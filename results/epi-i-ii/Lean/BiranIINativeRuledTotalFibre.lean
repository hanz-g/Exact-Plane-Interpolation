import BiranIINativeRuledMarkedTower

/-! The fibre total transform is the exact pullback of the original
projective-line O(1) along the actual composed ruling, including at
every infinitely near step. Hence every integer fibre twist in the
printed family is literally of one fixed marked line. -/
namespace BiranII.NativeRuledTotalFibre
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchFibreEuler
open BiranII.NativeRuledMarkedTower BiranII.NativeRuledTotalTransformEuler
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ruled_total_fibre_class
    {k : Type u} [Field k] {h : ℕ}
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {f : X ⟶ projectiveLine k} {r : ℕ}
    {T : NativeRuledTower k h X π f r}
    {S F : LineBundleClass X} {E : Fin r → LineBundleClass X}
    (hRoster : NativeRuledTotalTransformRoster k h s hs T S F E) :
    F = LineBundleClass.pullback f (projectiveLine.twistingSheafClass k 1) := by
  induction hRoster with
  | base => rfl
  | @step Y π f r t T m hm distinct S F E hPrior hCart ih =>
      let I : Y.IdealSheafData := ⨅ i, (m i).ker
      let β := I.blowupToBase
      change LineBundleClass.pullback β F =
        LineBundleClass.pullback (β ≫ f) (projectiveLine.twistingSheafClass k 1)
      rw [ih,LineBundleClass.pullback_comp]

theorem actual_native_ruled_total_marked_fibre_twist
    {k : Type u} [Field k] {h : ℕ}
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {f : X ⟶ projectiveLine k} {r : ℕ}
    {T : NativeRuledTower k h X π f r}
    {S F : LineBundleClass X} {E : Fin r → LineBundleClass X}
    (hRoster : NativeRuledTotalTransformRoster k h s hs T S F E)
    (x y : ℤ) (w : Fin r → ℕ) :
    nativeRuledTotalMarkedClass S F E x y w =
      nativeRuledTotalMarkedClass S F E x 0 w *
        LineBundleClass.pullback f (projectiveLine.twistingSheafClass k y) := by
  have hF := actual_native_ruled_total_fibre_class s hs hRoster
  have hPow : LineBundleClass.pullback f (projectiveLine.twistingSheafClass k y) = F^y := by
    rw [hF,← LineBundleClass.pullback_zpow]
    exact congrArg (LineBundleClass.pullback f)
      (projectiveLine.lineBundleClass_twistingSheaf_eq_zpow k y)
  unfold nativeRuledTotalMarkedClass
  rw [hPow,zpow_zero,mul_one]
  ac_rfl

end
end BiranII.NativeRuledTotalFibre
