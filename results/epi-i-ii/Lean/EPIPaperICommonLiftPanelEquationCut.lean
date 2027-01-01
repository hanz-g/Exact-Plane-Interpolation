import EPIPaperICommonLiftPanelExpansion

/-! The first-order defect restricts as a function in the plane frame. -/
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

variable {a : Div} (H : planeGrading R a.1.toNat) (ε : Γ(Surface (coordinates b),⊤))


theorem base_cut {X : Scheme.{u}} {O V : X.Opens} (i : V ⟶ O) (x : Γ(X,⊤)) :
    baseMap i (baseMap O.leTop x) = baseMap V.leTop x :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp O.leTop.op i.op) x).symm

variable {H ε}
theorem Panel.Equation.on_cut {P : Panel b} (E : P.Equation a H ε) (l : W ⟶ P.domain) :
    ambient b H W = (forget b a).app W ((strict b a).presheaf.map l.op E.eqn) +
      baseMap W.leTop ε • baseMap l E.off •
        ((coordinateFrame R P.coord a.1.toNat).over (down (coordinates b))
          (l.le.trans P.inside)).section₀ := by
  let M := upstairs (coordinates b) a.1.toNat
  have r := congrArg (M.presheaf.map l.op) E.record
  rw [map_add,M.map_smul,M.map_smul,← Hom.naturality_apply,base_cut] at r
  refine (global_cut (M:=M) (raised (coordinates b) H) l).symm.trans (r.trans ?_)
  exact congrArg (fun y => (forget b a).app W ((strict b a).presheaf.map l.op E.eqn) +
    baseMap W.leTop ε • baseMap l E.off • y)
    (pull_restrict (coordinateFrame R P.coord a.1.toNat) P.inside l)

end
end EPI.Incidence.Coble.TwoWeights.Lift
