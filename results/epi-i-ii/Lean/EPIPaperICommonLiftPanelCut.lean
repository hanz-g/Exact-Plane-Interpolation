import EPIPaperICommonLiftAllDegrees

/-! Record the same frame on every smaller open, with its actual scale. -/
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


theorem Panel.record_on (P : Panel b) (l : W ⟶ P.domain) (a : Div) :
    (forget b a).app W ((P.line a).restrict l).section₀ =
      baseMap l (P.scale a) • ((coordinateFrame R P.coord a.1.toNat).over
        (down (coordinates b)) (l.le.trans P.inside)).section₀ := by
  have r := Hom.naturality_apply (forget b a) l (P.line a).section₀
  rw [P.record a, (upstairs (coordinates b) a.1.toNat).map_smul] at r
  exact r.trans (congrArg (fun y => baseMap l (P.scale a) • y)
    (pull_restrict (coordinateFrame R P.coord a.1.toNat) P.inside l))

variable (q : U ≤ down (coordinates b) ⁻¹ᵁ face R 0)
    (t : U ≤ down (coordinates b) ⁻¹ᵁ outside (coordinates b)) (f : W ⟶ U)

theorem ordinary_on (a : Div) :
    (forget b a).app W (((ordinary h 0 q t).line a).restrict f).section₀ =
      ((coordinateFrame R 0 a.1.toNat).over (down (coordinates b)) (f.le.trans q)).section₀ := by
  refine ((ordinary h 0 q t).record_on f a).trans ?_
  change baseMap f 1 • _ = _
  rw [map_one,one_smul]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.Lift
