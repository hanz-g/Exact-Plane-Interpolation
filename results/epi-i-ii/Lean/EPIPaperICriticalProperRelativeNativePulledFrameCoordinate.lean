import EPIPaperICriticalProperRelativeTwistFrameModule
import EPIPaperICriticalNativeUnitPullbackStructural
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! On the genuine original D₊X₀, the pullback of the existing X₀ᴰ
module frame computes the canonical adjunction section by the true
structure-ring pullback. The weighted closed unit vanishes precisely
when that same coefficient lies in the actual ideal sheaf on the same
open. No global extension or Cartier premise is asserted. -/
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalProperRelativeNativePulledFrameCoordinate
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open EPIPaperI.CriticalNativeUnitPullbackStructural

set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

private def pullFrameOfIso {X Y : Scheme.{u}} (f : Y ⟶ X) {L : X.Modules}
    (e : L ≅ nativeUnit X) : (Scheme.Modules.pullback f).obj L ≅ nativeUnit Y :=
  (Scheme.Modules.pullback f).mapIso e ≪≫ nativePullbackUnitIso f

private theorem pullFrameOfIso_unit_app {X Y : Scheme.{u}} (f : Y ⟶ X) {L : X.Modules}
    (e : L ≅ nativeUnit X) (V : X.Opens) (s : Γ(L, V)) :
    (pullFrameOfIso f e).hom.app (f ⁻¹ᵁ V)
      (((pullbackPushforwardAdjunction f).unit.app L).app V s) =
        (f.app V).hom (e.hom.app V s) := by
  let P := Scheme.Modules.pullback f
  let G := Scheme.Modules.pushforward f
  let A := pullbackPushforwardAdjunction f
  let j := (nativePullbackUnitIso f).hom
  let O := nativeUnit X
  have h0 : e.hom ≫ A.unit.app O = A.unit.app L ≫ G.map (P.map e.hom) :=
    A.unit.naturality e.hom
  have hc : A.unit.app L ≫ G.map ((pullFrameOfIso f e).hom) =
      e.hom ≫ (A.unit.app O ≫ G.map j) := by
    change A.unit.app L ≫ G.map (P.map e.hom ≫ j) = _
    rw [Functor.map_comp, ← Category.assoc, ← h0, Category.assoc]
  have he := congrArg (fun h : L ⟶ G.obj (nativeUnit Y) => h.app V s) hc
  change (pullFrameOfIso f e).hom.app (f ⁻¹ᵁ V) ((A.unit.app L).app V s) =
    (G.map j).app V ((A.unit.app O).app V (e.hom.app V s)) at he
  exact he.trans (nativeUnit_pullback_app_structural f V (e.hom.app V s))

abbrev chartOpen (R : Type u) [CommRing R] := (XZeroOpen R).toScheme

/-- The frame on the actual pullback of the native X₀ twist, not on a
substitute polynomial module. -/
def original_X0_native_pulled_frame {Y : Scheme.{u}} (f : Y ⟶ chartOpen R) (D : ℕ) :
    (Scheme.Modules.pullback f).obj (chartTwist R D) ≅ nativeUnit Y :=
  pullFrameOfIso f (chartFrameIso R D)

theorem original_X0_native_pulled_frame_unit_value {Y : Scheme.{u}} (f : Y ⟶ chartOpen R)
    (D : ℕ) (V : (chartOpen R).Opens) (s : Γ(chartTwist R D, V)) :
    (original_X0_native_pulled_frame f D).hom.app (f ⁻¹ᵁ V)
      (((pullbackPushforwardAdjunction f).unit.app (chartTwist R D)).app V s) =
        (f.app V).hom ((chartFrameIso R D).hom.app V s) :=
  pullFrameOfIso_unit_app f (chartFrameIso R D) V s

/-- The genuine closed adjunction unit on the already pulled original
X₀ twist is zero iff its genuine frame coefficient lies in the named
ideal on that very open. -/
theorem original_X0_native_pulled_closed_unit_zero_iff {Y : Scheme.{u}}
    (f : Y ⟶ chartOpen R) (D : ℕ) (J : Y.IdealSheafData) (W : Y.Opens)
    (s : Γ((Scheme.Modules.pullback f).obj (chartTwist R D), W)) :
    (((pullbackPushforwardAdjunction J.subschemeι).unit.app
      ((Scheme.Modules.pullback f).obj (chartTwist R D))).app W s = 0) ↔
      (original_X0_native_pulled_frame f D).hom.app W s ∈ J.sections W := by
  let M := (Scheme.Modules.pullback f).obj (chartTwist R D)
  let i := J.subschemeι
  let e : M ≅ nativeUnit Y := original_X0_native_pulled_frame f D
  let g₀ := (pullFrameOfIso i e).hom.app (i ⁻¹ᵁ W)
  let q := ((pullbackPushforwardAdjunction i).unit.app M).app W
  let c : Γ(Y, W) := (e.hom.app W).hom s
  let g : Γ((Scheme.Modules.pullback i).obj M, i ⁻¹ᵁ W) → Γ(J.subscheme, i ⁻¹ᵁ W) :=
    fun t => g₀.hom t
  have hvalue : g (q.hom s) = (i.app W).hom c :=
    pullFrameOfIso_unit_app i e W s
  have hmem : c ∈ J.sections W ↔ (i.app W).hom c = 0 := J.mem_sections_iff
  have hz : g 0 = 0 := map_zero g₀.hom
  have hg : Function.Injective g := (ConcreteCategory.bijective_of_isIso g₀).injective
  change q.hom s = 0 ↔ c ∈ J.sections W
  exact ⟨fun h => hmem.mpr (hvalue.symm.trans ((congrArg g h).trans hz)),
    fun h => hg ((hvalue.trans (hmem.mp h)).trans hz.symm)⟩

end
end EPIPaperI.CriticalProperRelativeNativePulledFrameCoordinate
