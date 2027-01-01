import EPIPaperICommonLiftPatchInfinity

/-! For a panel above a mark the geometric chart satisfies the radial branch, with the same jet row at all ten marks. -/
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

variable {S : MarkedFibre v b} {C : Realized K (strict v A)}

variable (X : EquationData S C F w)
  {T : Thickening (parameter b S.e) (Thickening.central S.g)}
  {e : strict v A ≅ (pullback S.g).obj (strict b A)}
  {hp : T.p = Thickening.quotient S.g}
  (M : Presentation C S.g T (markedLine S.sep A) e hp (S.line A))
  (a : Div) {P : Panel b}

variable (B : Front S C) [IsIntegral (Surface (coordinates v))]


variable {j : Ten} (L : ProjectiveMarks.Window (coordinates b) j) (m : Fin 2)
  (r : Region (C.through S.g) (disc S.sep L m).val) (o : Meet B.region r)

theorem Front.radius_test :
    PatchEquation (M:=conormalBundle C.cartier) X.actual a w (B.φ X)
      (B.transition X M a (P:=exceptionalPanel S.sep L m) (X.at_mark L m) r o) := by
  have hz := radius_relation S.distinct S.σ S.τ m S.sep L S.e S.reduce (S.point j)
    S.g S.plane (S.line A) (S.square A) S.zero C r.inside X.reduces X.central (X.expansion j m)
  refine Or.inr ?_
  let z := coordinateChange B.plane o.first 0
  let ψ := radiusRing S.sep L m
  change Radial X.actual a w ((baseMap o.left).comp (B.φ X)) (baseMap o.right)
    (o.pull (baseMap o.second (ψ (MvPolynomial.X 0 ^ ordersOf A j)) * z ^ A.1.toNat))
    (o.pull (baseMap o.second (ψ (MvPolynomial.map S.τ (correction w j m))) * z ^ A.1.toNat))
    (o.pull (baseMap o.second (ψ (MvPolynomial.X 0 ^ ordersOf a j)) * z ^ a.1.toNat))
  rw [show z = 1 from change_zero B.plane o.first,one_pow,one_pow,mul_one,mul_one,mul_one]
  exact on_exception S.σ S.τ S.retract m S.sep L S.e S.reduce (S.point j)
    (C.through S.g) r.inside (S.along_zero C) B.plane B.region.inside o.inside
    o.first o.second o.left o.right X.actual a w (B.kernel X) hz

end
end EPI.Incidence.Coble.TwoWeights.Lift
