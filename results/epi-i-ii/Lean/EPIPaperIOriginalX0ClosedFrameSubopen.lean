import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import EPIPaperIOriginalClosedFrameUnitValue

/-! Use the same original closed-frame coordinate on every subopen of
the actual pulled X₀-chart, without assuming a model of the original blowup. -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0ClosedFrameSubopen

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalClosedFrameFactorCoordinate
open EPIPaperI.OriginalClosedFrameUnitValue

universe u
noncomputable section
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData)

/-- The actual unit for the original closed inclusion. This is the same
unit as in the global theorem, without importing its interpolation branch. -/
abbrev nativeClosedUnit (D : ℕ) :
    pulledTwist π D ⟶ (pushforward J.subschemeι).obj (actualClosedPullback π J D) :=
  (pullbackPushforwardAdjunction J.subschemeι).unit.app (pulledTwist π D)

/-- The same semantic X₀ frame, restricted in the original pulled twist. -/
def frameOn (D : ℕ) (U : Y.Opens) (hU : U ≤ chartPreimage π) :
    Γ(pulledTwist π D, U) :=
  (pulledTwist π D).presheaf.map (homOfLE hU).op (pulledX₀Frame π D)

abbrev closedScalarCoordinate (D : ℕ) :
    actualClosedPullback π J D ⟶ (pushforward (V π J).ι).obj (closedOpenUnit π J) :=
  (restrictAdjunction (V π J).ι).unit.app (actualClosedPullback π J D) ≫
    (pushforward (V π J).ι).map (closedModuleCoordinate π J D)

private abbrev onUpstairsOpen (D : ℕ) :=
  nativeClosedUnit π J D ≫ (pushforward J.subschemeι).map (closedScalarCoordinate π J D)

/-- Normalize on a subopen by restricting the already normalized frame
on the very same closed preimage. Only the original arrows occur. -/
private theorem coordinate_one (D : ℕ) (U : Y.Opens) (hU : U ≤ chartPreimage π) :
    (closedScalarCoordinate π J D).app (J.subschemeι ⁻¹ᵁ U)
      ((nativeClosedUnit π J D).app U (frameOn π D U hU)) =
    (1 : Γ((V π J).toScheme, (V π J).ι ⁻¹ᵁ (J.subschemeι ⁻¹ᵁ U))) := by
  let H := onUpstairsOpen π J D
  let k : U ⟶ chartPreimage π := homOfLE hU
  let r := ((Opens.map (V π J).ι.base).map ((Opens.map J.subschemeι.base).map k)).op
  have hW : H.app (chartPreimage π) (pulledX₀Frame π D) =
      (1 : Γ((V π J).toScheme, restrictedClosedOpen π J)) :=
    closedModuleCoordinate_raw_frame π J D
  have hN : H.app U (frameOn π D U hU) =
      ((V π J).toScheme.presheaf.map r).hom (H.app (chartPreimage π) (pulledX₀Frame π D)) :=
    H.mapPresheaf.naturality_apply k.op (pulledX₀Frame π D)
  change H.app U (frameOn π D U hU) = _
  exact hN.trans ((congrArg ((V π J).toScheme.presheaf.map r).hom hW).trans
    (map_one ((V π J).toScheme.presheaf.map r).hom))

/-- The closed restriction of a true frame multiple reads the original
coefficient under the two genuine section-ring maps, with no affine hypothesis. -/
theorem original_closedUnit_frame_smul_coefficient
    (D : ℕ) (U : Y.Opens) (hU : U ≤ chartPreimage π) (a : Γ(Y, U)) :
    (closedScalarCoordinate π J D).app (J.subschemeι ⁻¹ᵁ U)
      ((nativeClosedUnit π J D).app U (a • frameOn π D U hU)) =
    (((V π J).ι.app (J.subschemeι ⁻¹ᵁ U)).hom) ((J.subschemeι.app U).hom a) := by
  let i := J.subschemeι
  let T := i ⁻¹ᵁ U
  let v := (V π J).ι
  let w := frameOn π D U hU
  let q := nativeClosedUnit π J D
  let G := closedScalarCoordinate π J D
  let b : Γ(J.subscheme, T) := (i.app U).hom a
  let y : Γ(actualClosedPullback π J D, T) := q.app U w
  let c : Γ((V π J).toScheme, v ⁻¹ᵁ T) := (v.app T).hom b
  have hq : q.app U (a • w) = b • y := q.app_smul a w
  have hG := G.app_smul b y
  change G.app T (b • y) =
    c * (show Γ((V π J).toScheme, v ⁻¹ᵁ T) from G.app T y) at hG
  have hOne : G.app T y = (1 : Γ((V π J).toScheme, v ⁻¹ᵁ T)) :=
    coordinate_one π J D U hU
  exact (congrArg (fun z : Γ(actualClosedPullback π J D, T) => G.app T z) hq).trans
    (hG.trans ((congrArg (fun z : Γ((V π J).toScheme, v ⁻¹ᵁ T) => c * z) hOne).trans (mul_one c)))

/-- The native closed unit detects precisely membership in the same J
for multiples of this very frame, not just a fixed-degree global section. -/
theorem original_closedUnit_frame_smul_eq_zero_iff
    (D : ℕ) (U : Y.Opens) (hU : U ≤ chartPreimage π) (a : Γ(Y, U)) :
    (nativeClosedUnit π J D).app U (a • frameOn π D U hU) = 0 ↔ a ∈ J.sections U := by
  let i := J.subschemeι
  let T := i ⁻¹ᵁ U
  let v := (V π J).ι
  let ρ := (v.app T).hom
  let q := nativeClosedUnit π J D
  let y : Γ(actualClosedPullback π J D, T) := q.app U (frameOn π D U hU)
  let G := closedScalarCoordinate π J D
  have hv : T ≤ v.opensRange :=
    (i.preimage_mono hU).trans (Scheme.Opens.opensRange_ι (V π J)).ge
  let _ : IsIso (v.app T) := v.isIso_app T hv
  have hρ : Function.Injective ρ := (ConcreteCategory.bijective_of_isIso (v.app T)).1
  constructor
  · intro hz
    have hm := congrArg (fun t : Γ(actualClosedPullback π J D, T) => G.app T t) hz
    have hr := original_closedUnit_frame_smul_coefficient π J D U hU a
    exact J.mem_sections_iff.mpr (hρ (hr.symm.trans
      (hm.trans ((map_zero (G.app T).hom).trans (map_zero ρ).symm))))
  · intro ha
    have hz : (i.app U).hom a = 0 := J.mem_sections_iff.mp ha
    have hq : q.app U (a • frameOn π D U hU) = (i.app U).hom a • y :=
      q.app_smul a (frameOn π D U hU)
    exact hq.trans ((congrArg (fun b : Γ(J.subscheme, T) => b • y) hz).trans (zero_smul _ y))

end
end EPIPaperI.OriginalX0ClosedFrameSubopen
