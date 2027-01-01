import EPIPaperICommonLiftRadialCoefficient

/-! One coefficient square and the same choice of strict comparison for every twist. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {d : ℕ}


open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open RadialChart (radius restrictRing RingOf)

open BlowBase EPI.ActualNormalConnecting
open Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open EPI.PolynomialJet
attribute [local instance] Hartogs.over
attribute [local instance 2100] Field.toCommRing

open EPI.ActualNormalConnecting.Realized
open CentralJets
open EPI.ExtRow
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
variable {K : Type u} [Field K] {v : Ten → K × K} {b : Ten → R × R}
  {A D₀ : Div} {F : Bin K} {w : TestRow A → K}


structure MarkedFibre (v : Ten → K × K) (b : Ten → R × R) where
  distinct : Function.Injective v
  sep : Separated (coordinates b)
  σ : R →+* K
  τ : K →+* R
  retract : σ.comp τ = RingHom.id K
  e : R
  reduce : ∀ r, ∃ y, r = τ (σ r) + e*y
  centres : PlaneBase.change σ (coordinates b) = coordinates v
  g : Surface (coordinates v) ⟶ Surface (coordinates b)
  plane : down (coordinates v) ≫ planeMap σ = g ≫ down (coordinates b)
  zero : g.appTop (parameter b e) = 0

variable (S : MarkedFibre v b)

def MarkedFibre.line (a : Div) : strict v a ≅ (pullback S.g).obj (strict b a) :=
  (strict_change S.σ S.sep (separate S.distinct) S.g S.plane S.centres a).choose

theorem MarkedFibre.square (a : Div) :
    (S.line a).hom ≫ (pullback S.g).map (forget b a) =
      forget v a ≫ (raisedIso S.σ S.g S.plane a.1.toNat).inv :=
  (strict_change S.σ S.sep (separate S.distinct) S.g S.plane S.centres a).choose_spec

theorem MarkedFibre.point (j : Ten) : (S.σ (b j).1,S.σ (b j).2) = v j :=
  Prod.ext (congrFun (congrFun S.centres j) 0) (congrFun (congrFun S.centres j) 1)

theorem MarkedFibre.along_zero (C : Realized K (strict v A)) :
    (C.through S.g).appTop (parameter b S.e) = 0 := by
  rw [Realized.through,Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply,S.zero,map_zero]

end
end EPI.Incidence.Coble.TwoWeights.Lift
