import EPIPaperICommonLiftPanelEquation

/-! A polynomial expansion on the moving radial chart gives an equation of the strict line. -/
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


variable {a : Div} (H : planeGrading R a.1.toNat)

abbrev parameter (b : Ten → R × R) (e : R) :=
  Hartogs.scalar _ (BlowCenter.family (coordinates b)) e

theorem radial_read :
    ambient b H (disc h L i).val =
      radiusRing h L i (moving (b j) i (Hartogs.value H)) •
        ((coordinateFrame R 0 a.1.toNat).over (down (coordinates b)) (in_front h L i)).section₀ := by
  refine (front_value (down (coordinates b)) (in_front h L i) H).trans ?_
  rw [affine_radial]

def equation_of_expansion (e : R) (p z : Bin R)
    (r : moving (b j) i (Hartogs.value H) =
      MvPolynomial.X 0 ^ ordersOf a j * p + MvPolynomial.C e * z) :
    (exceptionalPanel h L i).Equation a H (parameter b e) := by
  let P := exceptionalPanel h L i
  let c : Γ(Surface (coordinates b),P.domain) := radiusRing h L i p
  let y : Γ(Surface (coordinates b),P.domain) := radiusRing h L i z
  refine ⟨c • (P.line a).section₀,y,?_⟩
  rw [(forget b a).app_smul,P.record,← mul_smul]
  let g := ((coordinateFrame R P.coord a.1.toNat).over (down (coordinates b)) P.inside).section₀
  change ambient b H P.domain = (c * P.scale a) • g + baseMap P.domain.leTop (parameter b e) • y • g
  rw [← mul_smul,← add_smul]
  refine (radial_read h L i (a:=a) H).trans ?_
  rw [r,map_add,map_mul,map_mul,mul_comm _ (radiusRing h L i p)]
  exact congrArg (fun x : Γ(Surface (coordinates b),P.domain) =>
    (c * P.scale a + x * y) •
      ((coordinateFrame R P.coord a.1.toNat).over (down (coordinates b)) P.inside).section₀)
      (base_radial h L i e).symm

end
end EPI.Incidence.Coble.TwoWeights.Lift
