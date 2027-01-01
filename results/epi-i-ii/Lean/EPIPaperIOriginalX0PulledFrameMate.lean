import EPIPaperIOriginalX0PulledFrameIso

/-! The native right mate and its actual section transport for the
original X₀ open square. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0PulledFrameMate

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalX0PulledFrameIso

universe u
noncomputable section
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K)

abbrev upstairsRight := pushforward (W π).ι ⋙ pushforward π
abbrev baseRight := pushforward (originalOpenFactor π) ⋙ pushforward (originalOpen K).ι
abbrev upstairsAdj := (pullbackPushforwardAdjunction π).comp (restrictAdjunction (W π).ι)
abbrev baseAdj :=
  (restrictAdjunction (originalOpen K).ι).comp (pullbackPushforwardAdjunction (originalOpenFactor π))

def originalOpenRightComparison : baseRight π ≅ upstairsRight π :=
  pushforwardComp (originalOpenFactor π) (originalOpen K).ι ≪≫
    pushforwardCongr (originalOpenFactor_comp π) ≪≫ (pushforwardComp (W π).ι π).symm

/-- The already frozen left mate is characterized by the genuine
right comparison, for any further actual morphism k. -/
theorem originalOpenMate_homEquiv (L : (originalPlane K).Modules) (N : (W π).toScheme.Modules)
    (k : (Scheme.Modules.pullback (originalOpenFactor π)).obj
      (L.restrict (originalOpen K).ι) ⟶ N) :
    (upstairsAdj π).homEquiv L N ((originalOpenPullbackComparison π).hom.app L ≫ k) =
      (baseAdj π).homEquiv L N k ≫ (originalOpenRightComparison π).hom.app N := by
  let A := upstairsAdj π
  let B := baseAdj π
  let R := originalOpenRightComparison π
  let C := B.ofNatIsoRight R
  let v := (originalOpenPullbackComparison π).hom.app L
  have hv : A.homEquiv L _ v = C.unit.app L :=
    Adjunction.homEquiv_leftAdjointUniq_hom_app A C L
  calc
    _ = (A.homEquiv L _ v) ≫ (upstairsRight π).map k := A.homEquiv_naturality_right v k
    _ = C.unit.app L ≫ (upstairsRight π).map k :=
      congrArg (fun h => h ≫ (upstairsRight π).map k) hv
    _ = C.homEquiv L N k := (C.homEquiv_unit L N k).symm
    _ = _ := Adjunction.homEquiv_ofNatIsoRight_apply B R k

/-- The right mate's component keeps precisely the equality of actual preimages. -/
theorem originalOpenRightComparison_app (N : (W π).toScheme.Modules)
    (U : (originalPlane K).Opens) :
    ((originalOpenRightComparison π).hom.app N).app U =
      N.presheaf.map (eqToHom
        (congrArg (fun f : (W π).toScheme ⟶ originalPlane K => f ⁻¹ᵁ U)
          (originalOpenFactor_comp π)).symm).op := by
  let f := originalOpenFactor π
  let j := (W π).ι
  let u := (originalOpen K).ι
  let h := originalOpenFactor_comp π
  change ((pushforwardComp f u).hom.app N ≫ (pushforwardCongr h).hom.app N ≫
      (pushforwardComp j π).inv.app N).app U = _
  simp only [Scheme.Modules.Hom.comp_app, pushforwardComp_hom_app_app, pushforwardComp_inv_app_app]
  exact pushforwardCongr_hom_app_app h U

/-- Read the actual composite unit through its two successive preimages. -/
theorem actualOpenCompositeUnit_app (L : (originalPlane K).Modules)
    (U : (originalPlane K).Opens) (s : Γ(L, U)) :
    ((upstairsAdj π).unit.app L).app U s =
      ((restrictAdjunction (W π).ι).unit.app ((Scheme.Modules.pullback π).obj L)).app
        (π ⁻¹ᵁ U) (((pullbackPushforwardAdjunction π).unit.app L).app U s) := by
  let N := ((Scheme.Modules.pullback π).obj L).restrict (W π).ι
  exact congrArg (fun f : L ⟶ (upstairsRight π).obj N => f.app U s)
    (Adjunction.comp_unit_app (pullbackPushforwardAdjunction π) (restrictAdjunction (W π).ι) L)

end
end EPIPaperI.OriginalX0PulledFrameMate
