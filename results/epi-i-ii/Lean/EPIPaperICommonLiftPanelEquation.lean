import EPIPaperICommonLiftPanelChange

/-! Store a local equation before specialization, together with its exact first-order defect. -/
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


abbrev ambient (b : Ten → R × R) {d : ℕ} (F : planeGrading R d)
    (U : (Surface (coordinates b)).Opens) :=
  (upstairs (coordinates b) d).presheaf.map U.leTop.op (raised (coordinates b) F)

structure Panel.Equation (P : Panel b) (a : Div) (H : planeGrading R a.1.toNat)
    (ε : Γ(Surface (coordinates b),⊤)) where
  eqn : Γ(strict b a,P.domain)
  off : Γ(Surface (coordinates b),P.domain)
  record : ambient b H P.domain = (forget b a).app P.domain eqn +
    baseMap P.domain.leTop ε • off •
      ((coordinateFrame R P.coord a.1.toNat).over (down (coordinates b)) P.inside).section₀

variable (m : Fin 3) (p : U ≤ down (coordinates b) ⁻¹ᵁ face R m)
  (t : U ≤ down (coordinates b) ⁻¹ᵁ outside (coordinates b))

def ordinary_eq : (ordinary h m p t).Equation a H ε := by
  let P := ordinary h m p t
  let e := (coordinateFrame R m a.1.toNat).over (down (coordinates b)) p
  let x : Γ(Surface (coordinates b),P.domain) := (e.at_self.surjective (ambient b H U)).choose
  refine ⟨x • (P.line a).section₀,0,?_⟩
  rw [zero_smul,smul_zero,add_zero,(forget b a).app_smul,P.record]
  rw [show P.scale a = 1 from rfl, one_smul]
  exact (e.at_self.surjective (ambient b H U)).choose_spec.symm

theorem ordinary_forget : (forget b a).app U (ordinary_eq h H ε m p t).eqn =
    ambient b H U := by
  have z := (ordinary_eq h H ε m p t).record
  rw [show (ordinary_eq h H ε m p t).off = 0 from rfl,zero_smul,smul_zero,add_zero] at z
  exact z.symm

end
end EPI.Incidence.Coble.TwoWeights.Lift
