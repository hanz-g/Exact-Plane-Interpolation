import EPIPaperICriticalProperRelativeTwistFrameModule
import Mathlib.CategoryTheory.Adjunction.Unique

/-! The actual open restriction mate on both sides of D₊X₀.
Works on the original proper family and also its same nonreduced
base change. No pullback-unit-of-unit import is used in this file. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalProperRelativeTwistFrameMate

open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame

set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ PlaneProj R)

abbrev W := π ⁻¹ᵁ XZeroOpen R

/-- The original morphism restricted to the actual inverse-image open. -/
def originalRelativeOpenFactor : (W π).toScheme ⟶ (XZeroOpen R).toScheme :=
  π.resLE (XZeroOpen R) (W π) le_rfl

theorem originalRelativeOpenFactor_comp :
    originalRelativeOpenFactor π ≫ (XZeroOpen R).ι = (W π).ι ≫ π := by
  rw [originalRelativeOpenFactor, Scheme.Hom.resLE_comp_ι]

/-- Mate of the native pushforward comparison for the actual open square. -/
def originalRelativeOpenPullbackComparison :
    Scheme.Modules.pullback π ⋙ restrictFunctor (W π).ι ≅
      restrictFunctor (XZeroOpen R).ι ⋙ Scheme.Modules.pullback (originalRelativeOpenFactor π) := by
  let u := (XZeroOpen R).ι
  let j := (W π).ι
  let f := originalRelativeOpenFactor π
  let R : pushforward f ⋙ pushforward u ≅ pushforward j ⋙ pushforward π :=
    pushforwardComp f u ≪≫ pushforwardCongr (originalRelativeOpenFactor_comp π) ≪≫ (pushforwardComp j π).symm
  let A := (pullbackPushforwardAdjunction π).comp (restrictAdjunction j)
  let B := (restrictAdjunction u).comp (pullbackPushforwardAdjunction f)
  let B' : (restrictFunctor u ⋙ Scheme.Modules.pullback f) ⊣ (pushforward j ⋙ pushforward π) :=
    B.ofNatIsoRight R
  exact A.leftAdjointUniq B'

abbrev upstairsRight := pushforward (W π).ι ⋙ pushforward π
abbrev baseRight := pushforward (originalRelativeOpenFactor π) ⋙ pushforward (XZeroOpen R).ι
abbrev upstairsAdj := (pullbackPushforwardAdjunction π).comp (restrictAdjunction (W π).ι)
abbrev baseAdj :=
  (restrictAdjunction (XZeroOpen R).ι).comp (pullbackPushforwardAdjunction (originalRelativeOpenFactor π))

def originalRelativeOpenRightComparison : baseRight π ≅ upstairsRight π :=
  pushforwardComp (originalRelativeOpenFactor π) (XZeroOpen R).ι ≪≫
    pushforwardCongr (originalRelativeOpenFactor_comp π) ≪≫ (pushforwardComp (W π).ι π).symm

/-- The already frozen left mate is characterized by the genuine
right comparison, for any further actual morphism k. -/
theorem originalRelativeOpenMate_homEquiv (L : (PlaneProj R).Modules) (N : (W π).toScheme.Modules)
    (k : (Scheme.Modules.pullback (originalRelativeOpenFactor π)).obj
      (L.restrict (XZeroOpen R).ι) ⟶ N) :
    (upstairsAdj π).homEquiv L N ((originalRelativeOpenPullbackComparison π).hom.app L ≫ k) =
      (baseAdj π).homEquiv L N k ≫ (originalRelativeOpenRightComparison π).hom.app N := by
  let A := upstairsAdj π
  let B := baseAdj π
  let R := originalRelativeOpenRightComparison π
  let C := B.ofNatIsoRight R
  let v := (originalRelativeOpenPullbackComparison π).hom.app L
  have hv : A.homEquiv L _ v = C.unit.app L :=
    Adjunction.homEquiv_leftAdjointUniq_hom_app A C L
  calc
    _ = (A.homEquiv L _ v) ≫ (upstairsRight π).map k := A.homEquiv_naturality_right v k
    _ = C.unit.app L ≫ (upstairsRight π).map k :=
      congrArg (fun h => h ≫ (upstairsRight π).map k) hv
    _ = C.homEquiv L N k := (C.homEquiv_unit L N k).symm
    _ = _ := Adjunction.homEquiv_ofNatIsoRight_apply B R k

/-- The right mate's component keeps precisely the equality of actual preimages. -/
theorem originalRelativeOpenRightComparison_app (N : (W π).toScheme.Modules)
    (U : (PlaneProj R).Opens) :
    ((originalRelativeOpenRightComparison π).hom.app N).app U =
      N.presheaf.map (eqToHom
        (congrArg (fun f : (W π).toScheme ⟶ PlaneProj R => f ⁻¹ᵁ U)
          (originalRelativeOpenFactor_comp π)).symm).op := by
  let f := originalRelativeOpenFactor π
  let j := (W π).ι
  let u := (XZeroOpen R).ι
  let h := originalRelativeOpenFactor_comp π
  change ((pushforwardComp f u).hom.app N ≫ (pushforwardCongr h).hom.app N ≫
      (pushforwardComp j π).inv.app N).app U = _
  simp only [Scheme.Modules.Hom.comp_app, pushforwardComp_hom_app_app, pushforwardComp_inv_app_app]
  exact pushforwardCongr_hom_app_app h U

/-- Read the actual composite unit through its two successive preimages. -/
theorem actualOpenCompositeUnit_app (L : (PlaneProj R).Modules)
    (U : (PlaneProj R).Opens) (s : Γ(L, U)) :
    ((upstairsAdj π).unit.app L).app U s =
      ((restrictAdjunction (W π).ι).unit.app ((Scheme.Modules.pullback π).obj L)).app
        (π ⁻¹ᵁ U) (((pullbackPushforwardAdjunction π).unit.app L).app U s) := by
  let N := ((Scheme.Modules.pullback π).obj L).restrict (W π).ι
  exact congrArg (fun f : L ⟶ (upstairsRight π).obj N => f.app U s)
    (Adjunction.comp_unit_app (pullbackPushforwardAdjunction π) (restrictAdjunction (W π).ι) L)

end
end EPIPaperI.CriticalProperRelativeTwistFrameMate
