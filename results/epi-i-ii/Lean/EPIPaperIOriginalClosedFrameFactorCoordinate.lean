import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import EPIPaperIOriginalX0BaseFrameModule
import EPIPaperIOriginalX0PulledSectionNaturality
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! Pull back the actual base coordinate to the honest open of the
original closed scheme. Use the native adjunction and its actual right mate. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalClosedFrameFactorCoordinate

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalX0BaseFrameModule EPIPaperI.OriginalX0PulledSectionNaturality

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData)

abbrev V := J.subschemeι ⁻¹ᵁ chartPreimage π

/-- The actual factor is the restriction of the original composite:
no user-supplied identification with a different marked blowup. -/
def closedToBaseOpen : (V π J).toScheme ⟶ (originalOpen K).toScheme :=
  (J.subschemeι ≫ π).resLE (originalOpen K) (V π J) (by
    change J.subschemeι ⁻¹ᵁ (π ⁻¹ᵁ originalOpen K) ≤ (J.subschemeι ≫ π) ⁻¹ᵁ originalOpen K
    rw [Scheme.Hom.comp_preimage])

theorem closedToBaseOpen_square :
    closedToBaseOpen π J ≫ (originalOpen K).ι = ((V π J).ι ≫ J.subschemeι) ≫ π := by
  unfold closedToBaseOpen
  rw [Scheme.Hom.resLE_comp_ι, Category.assoc]

abbrev planeTwist (D : ℕ) := Proj.twistingSheaf (grade K) (D : ℤ)

abbrev closedOpenUnit : (V π J).toScheme.Modules :=
  SheafOfModules.unit (V π J).toScheme.ringCatSheaf

abbrev closedRestrictedTwist (D : ℕ) :=
  ((pullback J.subschemeι).obj (pulledTwist π D)).restrict (V π J).ι

abbrev rightClosed :=
  (pushforward (V π J).ι ⋙ pushforward J.subschemeι) ⋙ pushforward π

abbrev rightBase :=
  pushforward (closedToBaseOpen π J) ⋙ pushforward (originalOpen K).ι

/-- The canonical preimage comparison: the only non-identity component
on section carriers is the equality induced by the real scheme square. -/
def rightComparison : rightBase π J ≅ rightClosed π J :=
  pushforwardComp (closedToBaseOpen π J) (originalOpen K).ι ≪≫
    pushforwardCongr (closedToBaseOpen_square π J) ≪≫
    (pushforwardComp ((V π J).ι ≫ J.subschemeι) π).symm ≪≫
    Functor.isoWhiskerRight (pushforwardComp (V π J).ι J.subschemeι).symm (pushforward π)

abbrev closedAdjunction :=
  (pullbackPushforwardAdjunction π).comp
    ((pullbackPushforwardAdjunction J.subschemeι).comp (restrictAdjunction (V π J).ι))

/-- One transposition along the actual morphism f of the true normalized
base coefficient followed by the structure-sheaf ring map. Defining this
using the native Hom equivalence avoids requiring a second ringed-site
typeclass argument for pullback. -/
def baseCoordinateAdjunct (D : ℕ) : planeTwist (K := K) D ⟶
    (rightBase π J).obj (closedOpenUnit π J) :=
  (restrictAdjunction (originalOpen K).ι).homEquiv (planeTwist (K := K) D)
    ((pushforward (closedToBaseOpen π J)).obj (closedOpenUnit π J))
    (chartCoefficient K D ≫
      SheafOfModules.unitToPushforwardObjUnit (closedToBaseOpen π J).toRingCatSheafHom)

/-- The original closed frame coordinate on V: the adjoint description of
pulling the same base morphism along f and comparing the two routes. -/
def closedModuleCoordinate (D : ℕ) : closedRestrictedTwist π J D ⟶ closedOpenUnit π J :=
  ((closedAdjunction π J).homEquiv (planeTwist (K := K) D) (closedOpenUnit π J)).symm
    (baseCoordinateAdjunct π J D ≫ (rightComparison π J).hom.app (closedOpenUnit π J))

/-- The compatibility with the actual composite unit (not merely an
isomorphism of carriers). This is useful before evaluating any frame. -/
theorem closedModuleCoordinate_unit (D : ℕ) :
    (closedAdjunction π J).unit.app (planeTwist (K := K) D) ≫
        (rightClosed π J).map (closedModuleCoordinate π J D) =
      baseCoordinateAdjunct π J D ≫ (rightComparison π J).hom.app (closedOpenUnit π J) := by
  let A := closedAdjunction π J
  let L := planeTwist (K := K) D
  let O := closedOpenUnit π J
  let h := baseCoordinateAdjunct π J D ≫ (rightComparison π J).hom.app O
  change A.unit.app L ≫ (rightClosed π J).map ((A.homEquiv L O).symm h) = h
  exact (A.homEquiv_unit L O ((A.homEquiv L O).symm h)).symm.trans
    ((A.homEquiv L O).apply_symm_apply h)

/-- The four right comparisons are precisely the transport of genuine
preimages, acting as identity except for the equality from the square. -/
theorem rightComparison_app (N : (V π J).toScheme.Modules) (A : (originalPlane K).Opens) :
    ((rightComparison π J).hom.app N).app A =
      N.presheaf.map (eqToHom
        (congrArg (fun f : (V π J).toScheme ⟶ originalPlane K => f ⁻¹ᵁ A)
          (closedToBaseOpen_square π J)).symm).op := by
  let j := (V π J).ι
  let i := J.subschemeι
  let u := (originalOpen K).ι
  let f := closedToBaseOpen π J
  let S := closedToBaseOpen_square π J
  have h : ((pushforwardCongr S).hom.app N).app A =
      N.presheaf.map (eqToHom
        (congrArg (fun k : (V π J).toScheme ⟶ originalPlane K => k ⁻¹ᵁ A) S).symm).op :=
    pushforwardCongr_hom_app_app S A
  change
    ((pushforwardComp f u).hom.app N ≫ (pushforwardCongr S).hom.app N ≫
      (pushforwardComp (j ≫ i) π).inv.app N ≫
      (pushforward π).map ((pushforwardComp j i).inv.app N)).app A = _
  simp only [Scheme.Modules.Hom.comp_app, pushforwardComp_hom_app_app,
    pushforwardComp_inv_app_app, pushforward_map_app]
  exact h

end
end EPIPaperI.OriginalClosedFrameFactorCoordinate
