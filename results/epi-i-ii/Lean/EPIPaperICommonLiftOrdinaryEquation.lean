import EPIPaperICommonLiftReadTransport

/-! The ordinary strict equation is the affine polynomial times the strict frame. -/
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
    (t : U ≤ down (coordinates b) ⁻¹ᵁ outside (coordinates b))


theorem ordinary_scale (a : Div) :
    (forget b a).app U ((ordinary h 0 q t).line a).section₀ =
      ((coordinateFrame R 0 a.1.toNat).over (down (coordinates b)) q).section₀ := by
  let P := ordinary h 0 q t
  exact (P.record a).trans (by rw [show P.scale a = 1 from rfl,one_smul];rfl)

theorem ordinary_value {a : Div} (H : planeGrading R a.1.toNat) (ε : Γ(Surface (coordinates b),⊤)) :
    (ordinary_eq h H ε 0 q t).eqn =
      (show Γ(Surface (coordinates b),(ordinary h 0 q t).domain) from
        affineRing (down (coordinates b)) q (Hartogs.value H)) •
        ((ordinary h 0 q t).line a).section₀ := by
  have := forget_mono b a
  apply mono_section (forget b a) U
  let s : Γ(strict b a,U) := ((ordinary h 0 q t).line a).section₀
  let c := affineRing (down (coordinates b)) q (Hartogs.value H)
  refine (ordinary_forget h H ε 0 q t).trans ((front_value (down (coordinates b)) q H).trans ?_)
  exact (congrArg (fun y => c • y) (ordinary_scale h q t a).symm).trans
    ((forget b a).app_smul c s).symm

end
end EPI.Incidence.Coble.TwoWeights.Lift
