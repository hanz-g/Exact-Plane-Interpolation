import EPIPaperICriticalOriginalProperRelativeWeightedNativeClosedFrameFactor
import EPIPaperICriticalProperRelativeNativePulledFrameCoordinate
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Only the two actual adjunctions and the original closed frame, no unit equalities. -/
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open EPIPaperI.CriticalProperRelativeBaseCover
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalNativeUnitPullbackStructural
open EPIPaperI.CriticalProperRelativeNativePulledFrameCoordinate
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedLeftCartesian

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra
variable (p : Marks k) (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)

local notation "U" => XZeroOpen (Base k)
local notation "π" => originalRelativeTwoOpenProjection p hp
local notation "J" => actualWeightedOnProperRelative p hp n
local notation "i" => Scheme.IdealSheafData.subschemeι (actualWeightedOnProperRelative p hp n)

abbrev closedNativeRight := Scheme.Modules.pushforward i ⋙ Scheme.Modules.pushforward π

abbrev baseNativeRight := Scheme.Modules.pushforward (original_weighted_closed_factors_to_X0 p hp n) ⋙
    Scheme.Modules.pushforward (U).ι

abbrev closedNativeLeft := Scheme.Modules.pullback π ⋙ Scheme.Modules.pullback i

abbrev baseNativeLeft := restrictFunctor (U).ι ⋙
    Scheme.Modules.pullback (original_weighted_closed_factors_to_X0 p hp n)

def actualClosedAdj : closedNativeLeft p hp n ⊣ closedNativeRight p hp n :=
  (pullbackPushforwardAdjunction π).comp (pullbackPushforwardAdjunction i)

def nativeClosedBaseAdj : baseNativeLeft p hp n ⊣ baseNativeRight p hp n :=
  (restrictAdjunction (U).ι).comp
    (pullbackPushforwardAdjunction (original_weighted_closed_factors_to_X0 p hp n))

def actual_closed_right_comparison : baseNativeRight p hp n ≅ closedNativeRight p hp n :=
  pushforwardComp (original_weighted_closed_factors_to_X0 p hp n) (U).ι ≪≫
    pushforwardCongr (original_weighted_closed_factors_to_X0_comp p hp n) ≪≫ (pushforwardComp i π).symm

def actual_proper_closed_left_mate : closedNativeLeft p hp n ≅ baseNativeLeft p hp n :=
  (actualClosedAdj p hp n).leftAdjointUniq
    ((nativeClosedBaseAdj p hp n).ofNatIsoRight (actual_closed_right_comparison p hp n))

/-- The actual closed pullback of π*O(D); the second factor is the verified
original native X₀ frame pulled through the true factor of the closed immersion. -/
def actual_proper_closed_twist_frame (D : ℕ) :
    (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))) ≅
      nativeUnit (J).subscheme :=
  (actual_proper_closed_left_mate p hp n).app (Twist (Base k) (D : ℤ)) ≪≫
    original_X0_native_pulled_frame (original_weighted_closed_factors_to_X0 p hp n) D

end
end EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
