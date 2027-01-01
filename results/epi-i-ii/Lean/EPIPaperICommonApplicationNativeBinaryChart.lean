import EPIPaperICommonApplicationThreeActualMarkedSections
import EPIPaperIOriginalBinaryPolynomialTwistingGlobalSurjectivity
import EPIPaperIActualOriginalFirstConductorSquareLine
import EPIPaperISectionCurveEquation
import EPIPaperICommonLiftPlaneFrames

/-! Read each homogeneous global section of an arbitrary binary twist in a canonical chart frame. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.ProjCoordinates (space graded lin inclusion dehom affineRead)
open EPI.Incidence.Coble.SectionCurve (form twist patch fraction)
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.CobleOppositeRuling
open Proj.twistingSheaf BinaryFrame
open EPI.Incidence.Coble.FirstNormalNativeConductor
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {d : ℕ}


theorem binary_cover (K : Type u) [Field K] :
    (⨆ j : ULift.{u} (Fin (1+1)), patch (R:=K) j.down) = ⊤ := by
  have r := ProjCoordinates.open_union K 1
  simp only [ProjCoordinates.inclusion_range] at r
  exact top_unique (r.ge.trans (iSup_le (fun i => le_iSup
    (fun j : ULift.{u} (Fin (1+1)) => patch (R:=K) j.down) (ULift.up i))))

abbrev oldTwist (K : Type u) [Field K] (n : ℤ) : InvertibleSheaf (space K 1) :=
  ⟨Proj.twistingSheaf (graded K 1) n,Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (𝒜:=graded K 1) (fun i : ULift.{u} (Fin (1+1)) => MvPolynomial.X i.down)
    (fun i => lin K i.down) (binary_cover K) _⟩

def binaryChart (K : Type u) [Field K] (i : Fin 2) (d : ℕ) :
    LineFrame (twist K 1 d) (patch (R:=K) i) where
  section₀ := chartGenerator (d : ℤ) _ (lin K i) _ le_rfl
  frame V j := (chartSectionsLinearEquiv (d : ℤ) _ (lin K i) V j.le).bijective

theorem binary_chart_read (i : Fin 2) (F : BinaryForm K d) :
    (binaryChart K i d).read (form F) =
      Proj.awayToSection (graded K 1) (MvPolynomial.X i) (fraction i F) := by
  apply (LineFrame.read_eq _ _ _).mpr
  exact toTwistingSheaf_eq_smul_chartGenerator _ F (lin K i)

theorem binary_form_exists (s : Γ(twist K 1 d,⊤)) :
    ∃ F : BinaryForm K d, form F = s :=
  EPIPaperI.OriginalBinaryPolynomialTwisting.globalToTwistingSheaf_surjective K d s

end
end EPI.Incidence.Coble.TwoWeights.Applications
