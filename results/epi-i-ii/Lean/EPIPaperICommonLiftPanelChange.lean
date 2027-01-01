import EPIPaperICommonLiftPanelCut

/-! The transition scalar is the exceptional factor times the degree power of the homogeneous ratio. -/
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
variable {b : Ten → R × R} {j : Ten}
 (h : Separated (coordinates b)) (L : ProjectiveMarks.Window (coordinates b) j) (i : Fin 2)

variable {U W : (Surface (coordinates b)).Opens}
variable (q : U ≤ down (coordinates b) ⁻¹ᵁ face R 0)
    (t : U ≤ down (coordinates b) ⁻¹ᵁ outside (coordinates b)) (f : W ⟶ U)



abbrev coordinateChange (m : Fin 3) :=
  atOpen (down (coordinates b)) (f.le.trans q) (ratio R m)

theorem change_zero : coordinateChange q f 0 = 1 := by
  have e := change_on (down (coordinates b)) (f.le.trans q) 0 (f.le.trans q) 1
  rw [pow_one] at e
  exact ((coordinateFrame R 0 1).over (down (coordinates b)) (f.le.trans q)).at_self.injective
    (e.symm.trans (one_smul _ _).symm)

theorem Panel.change (P : Panel b) (l : W ⟶ P.domain) (a : Div) :
    ((P.line a).restrict l).section₀ =
      (baseMap l (P.scale a) * coordinateChange q f P.coord ^ a.1.toNat) •
        (((ordinary h 0 q t).line a).restrict f).section₀ := by
  have := forget_mono b a
  apply mono_section (forget b a) W
  rw [P.record_on,(forget b a).app_smul,ordinary_on,mul_smul]
  exact congrArg (fun y => baseMap l (P.scale a) • y)
    (change_on (down (coordinates b)) (f.le.trans q) P.coord (l.le.trans P.inside) a.1.toNat)

theorem radius_change (l : W ⟶ (disc h L i).val) (a : Div) :
    (((exceptionalPanel h L i).line a).restrict l).section₀ =
      baseMap l (radiusRing h L i (MvPolynomial.X 0 ^ ordersOf a j)) •
        (((ordinary h 0 q t).line a).restrict f).section₀ := by
  refine ((exceptionalPanel h L i).change h q t f l a).trans ?_
  change (_ * coordinateChange q f 0 ^ a.1.toNat) • _ = _
  rw [change_zero,one_pow,mul_one]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.Lift
