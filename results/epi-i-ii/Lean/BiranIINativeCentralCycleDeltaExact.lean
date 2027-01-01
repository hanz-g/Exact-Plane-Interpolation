import BiranIINativeCentralCycleEulerStep
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian

namespace BiranII.NativeCentralCycleDenseEuler
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeCentralCycleEulerStep BiranII.NativeProperCoherentDimensionVanishing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_central_cycle_delta_add_shortExact
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [IsProper (X ↘ Spec (CommRingCat.of k))]
    (hDim : topologicalKrullDim X ≤ 1) (L : InvertibleSheaf X)
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [S.X₁.IsFinitePresentation] [S.X₂.IsFinitePresentation] :
    centralTwistEulerDelta k L.obj S.X₂ =
      centralTwistEulerDelta k L.obj S.X₁ + centralTwistEulerDelta k L.obj S.X₃ := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
  let _ : L.obj.IsFinitePresentation := inferInstance
  have hDim' : topologicalKrullDim X < 2 := hDim.trans_lt (by decide)
  have hVan (M : X.Modules) [M.IsFinitePresentation] : Subsingleton (Cohomology M 2) :=
    actual_native_proper_coherent_dimension_vanishing (k := k) (X := X) M 2 hDim'
  have hFin (M : X.Modules) [M.IsFinitePresentation] (n : ℕ) :
      FiniteDimensional k (Cohomology M n) :=
    AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper k M n
  have hRaw := eulerCharBelow_eq_add k hS 2
    (fun n _ _ => hFin S.X₁ n) (fun n _ => hFin S.X₂ n) (hVan S.X₁)
  have hTw : eulerCharBelow k X (L.obj ⊗ S.X₂) 2 =
      eulerCharBelow k X (L.obj ⊗ S.X₁) 2 + eulerCharBelow k X (L.obj ⊗ S.X₃) 2 :=
    eulerCharBelow_eq_add k (shortExact_map_tensorLeft L.obj hS) 2
      (fun n _ _ => hFin (L.obj ⊗ S.X₁) n) (fun n _ => hFin (L.obj ⊗ S.X₂) n)
      (hVan (L.obj ⊗ S.X₁))
  unfold centralTwistEulerDelta
  omega

end
end BiranII.NativeCentralCycleDenseEuler
