import EPIPaperICommonLiftPanelEquationCut

/-! The same change of coordinates carries both the diagonal and the off-diagonal coefficient. -/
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



variable {a : Div} {H : planeGrading R a.1.toNat} {ε : Γ(Surface (coordinates b),⊤)}

theorem ordinary_ambient (m : Fin 3) (p : U ≤ down (coordinates b) ⁻¹ᵁ face R m) :
    (forget b a).app W ((strict b a).presheaf.map f.op (ordinary_eq h H ε m p t).eqn) =
      ambient b H W := by
  refine (Hom.naturality_apply (forget b a) f (ordinary_eq h H ε m p t).eqn).trans ?_
  refine (congrArg ((upstairs (coordinates b) a.1.toNat).presheaf.map f.op)
    (ordinary_forget h H ε m p t)).trans ?_
  exact global_cut (M:=upstairs (coordinates b) a.1.toNat) (raised (coordinates b) H) f

theorem Panel.Equation.transition {P : Panel b} (E : P.Equation a H ε) (l : W ⟶ P.domain) :
    (strict b a).presheaf.map f.op (ordinary_eq h H ε 0 q t).eqn =
      (strict b a).presheaf.map l.op E.eqn +
      baseMap W.leTop ε • (baseMap l E.off * coordinateChange q f P.coord ^ a.1.toNat) •
        (((ordinary h 0 q t).line a).restrict f).section₀ := by
  have := forget_mono b a
  apply mono_section (forget b a) W
  rw [ordinary_ambient,map_add,(forget b a).app_smul,(forget b a).app_smul,ordinary_on,
    E.on_cut l,change_on (down (coordinates b)) (f.le.trans q) P.coord (l.le.trans P.inside),
    mul_smul]

end
end EPI.Incidence.Coble.TwoWeights.Lift
