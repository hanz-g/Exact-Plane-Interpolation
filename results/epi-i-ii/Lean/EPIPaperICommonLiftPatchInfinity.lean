import EPIPaperICommonLiftMarkedTransition

/-! The chart of the real extension satisfies the reciprocal branch of the jet criterion, including the chart indexed by zero. -/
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


variable {V : (Surface (coordinates b)).Opens} (m : Fin 3)
  (q : V ≤ down (coordinates b) ⁻¹ᵁ face R m)
  (t : V ≤ down (coordinates b) ⁻¹ᵁ outside (coordinates b))
  (r : Region (C.through S.g) V) (o : Meet B.region r)

theorem Front.plain_test :
    PatchEquation (M:=conormalBundle C.cartier) X.actual a w (B.φ X)
      (B.transition X M a (P:=ordinary S.sep m q t)
        (ordinary_eq S.sep X.H (parameter b S.e) m q t) r o) := by
  obtain ⟨y,yu,h⟩ := on_infinity S.τ B.plane (C.through S.g) B.region.inside r.inside
    o.inside o.first o.second o.left o.right (B.kernel X) q
  let z := coordinateChange B.plane o.first m
  refine Or.inl ⟨o.pull z,y,yu,h,?_,?_,?_⟩
  · change o.pull (baseMap o.second 1 * z ^ A.1.toNat) = _
    rw [map_one,one_mul,map_pow,← X.actual.degree,Int.toNat_natCast]
  · change o.pull (baseMap o.second 0 * z ^ A.1.toNat) = 0
    rw [map_zero,zero_mul,map_zero]
  · change o.pull (baseMap o.second 1 * z ^ a.1.toNat) = _
    rw [map_one,one_mul,map_pow]

end
end EPI.Incidence.Coble.TwoWeights.Lift
