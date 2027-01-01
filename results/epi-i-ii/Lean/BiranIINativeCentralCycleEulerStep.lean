import BiranIINativeProperCoherentDimensionVanishing
import TauCeti.AlgebraicGeometry.IdealSheaf.QuotientSequence
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

/-! Actual degree dévissage on the same proper possibly nonreduced
central curve of Paper II Proposition 2.1. At each successive
product of component ideals the actual restriction sequence is
short exact, and its Euler difference is transferred to the
component by the native projection formula. -/
namespace BiranII.NativeCentralCycleEulerStep
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeProperCoherentDimensionVanishing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def centralTwistEulerDelta (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] (L M : X.Modules) : ℤ :=
  eulerCharBelow k X (L ⊗ M) 2 - eulerCharBelow k X M 2

/-- One exact product-ideal step of the central curve filtration.
The term on the actual closed component is the restriction of the
previous ideal sheaf, not its image as an ideal of the component. -/
theorem actual_native_central_cycle_product_euler_step
    (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))]
    [IsProper (X ↘ Spec (CommRingCat.of k))]
    (hDim : topologicalKrullDim X ≤ 1)
    (I J : X.IdealSheafData) (L : InvertibleSheaf X) :
    letI : I.subscheme.Over (Spec (CommRingCat.of k)) :=
      ⟨I.subschemeι ≫ X ↘ Spec (CommRingCat.of k)⟩
    centralTwistEulerDelta k L.obj J.sheaf =
      centralTwistEulerDelta k L.obj (I * J).sheaf +
        centralTwistEulerDelta k ((Scheme.Modules.pullback I.subschemeι).obj L.obj)
          ((Scheme.Modules.pullback I.subschemeι).obj J.sheaf) := by
  let _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (CommRingCat.of k))
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
  let _ : J.sheaf.IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian J.sheaf).isFinitePresentation
  let _ : (I * J).sheaf.IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian (I * J).sheaf).isFinitePresentation
  let _ : L.obj.IsFinitePresentation := inferInstance
  let i := I.subschemeι
  let _ : I.subscheme.Over (Spec (CommRingCat.of k)) :=
    ⟨i ≫ X ↘ Spec (CommRingCat.of k)⟩
  let _ : i.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let N := (Scheme.Modules.pullback i).obj J.sheaf
  let P := (Scheme.Modules.pushforward i).obj N
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hDim' : topologicalKrullDim X < 2 := hDim.trans_lt (by decide)
  have hVan (M : X.Modules) [M.IsFinitePresentation] :
      Subsingleton (Cohomology M 2) :=
    actual_native_proper_coherent_dimension_vanishing (k := k) (X := X) M 2 hDim'
  have hFin (M : X.Modules) [M.IsFinitePresentation] (n : ℕ) :
      FiniteDimensional k (Cohomology M n) :=
    AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper k M n
  have hRaw : eulerCharBelow k X J.sheaf 2 =
      eulerCharBelow k X (I * J).sheaf 2 + eulerCharBelow k X P 2 :=
    eulerCharBelow_eq_add k (I.shortExact_restrictionSequence J) 2
      (fun n _ _ => hFin (I * J).sheaf n) (fun n _ => hFin J.sheaf n)
      (hVan (I * J).sheaf)
  have hTw : eulerCharBelow k X (L.obj ⊗ J.sheaf) 2 =
      eulerCharBelow k X (L.obj ⊗ (I * J).sheaf) 2 +
        eulerCharBelow k X (L.obj ⊗ P) 2 :=
    eulerCharBelow_eq_add k (shortExact_map_tensorLeft L.obj
      (I.shortExact_restrictionSequence J)) 2
      (fun n _ _ => hFin (L.obj ⊗ (I * J).sheaf) n)
      (fun n _ => hFin (L.obj ⊗ J.sheaf) n) (hVan (L.obj ⊗ (I * J).sheaf))
  let e : L.obj ⊗ P ≅ (Scheme.Modules.pushforward i).obj
      (((Scheme.Modules.pullback i).obj L.obj) ⊗ N) :=
    (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i E).app N
  have hP : eulerCharBelow k X P 2 = eulerCharBelow k I.subscheme N 2 :=
    Scheme.Hom.eulerCharBelow_pushforward i k N 2
  rw [hP] at hRaw
  rw [eulerCharBelow_congr k e 2,
    Scheme.Hom.eulerCharBelow_pushforward i k _ 2] at hTw
  change eulerCharBelow k X (L.obj ⊗ J.sheaf) 2 - eulerCharBelow k X J.sheaf 2 =
    (eulerCharBelow k X (L.obj ⊗ (I * J).sheaf) 2 -
      eulerCharBelow k X (I * J).sheaf 2) +
    (eulerCharBelow k I.subscheme (((Scheme.Modules.pullback i).obj L.obj) ⊗ N) 2 -
      eulerCharBelow k I.subscheme N 2)
  omega

end
end BiranII.NativeCentralCycleEulerStep
