import EPIPaperICommonLiftMarkedFibre

/-! One plane form and one jet row determine the equation on every panel. -/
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


structure EquationData (S : MarkedFibre v b) (C : Realized K (strict v A))
    (F : Bin K) (w : TestRow A → K) where
  actual : Actual v A F
  central : (planeEquiv S.distinct A C.section₀).val = F
  H : planeGrading R A.1.toNat
  reduces : MvPolynomial.map S.σ (Hartogs.value H) = F
  expansion : ∀ j m, Expanded (b j) m (ordersOf A j) (Hartogs.value H) S.e
    (MvPolynomial.map S.τ (correction w j m))

variable (X : EquationData S C F w)

theorem EquationData.upstairs_eq :
    (forget v A).app ⊤ C.section₀ = raised (coordinates v) (mapped S.σ X.H) :=
  (planeEquiv_eq S.distinct A C.section₀ _).mp
    (X.central.trans ((mapped_value S.σ X.H).trans X.reduces).symm)

abbrev EquationData.at_panel (P : Panel b) := P.Equation A X.H (parameter b S.e)

theorem EquationData.fiber {P : Panel b} (E : X.at_panel P) :
    S.g.pullbackSections (strict b A) P.domain E.eqn = (S.line A).hom.app (S.g ⁻¹ᵁ P.domain)
      ((strict v A).presheaf.map (S.g ⁻¹ᵁ P.domain).leTop.op C.section₀) :=
  E.specializes S.σ S.g S.plane (S.line A) (S.square A) S.zero X.upstairs_eq

def EquationData.at_mark {j : Ten} (L : ProjectiveMarks.Window (coordinates b) j) (m : Fin 2) :
    X.at_panel (exceptionalPanel S.sep L m) :=
  on_disc S.sep L m X.H (X.expansion j m)

end
end EPI.Incidence.Coble.TwoWeights.Lift
