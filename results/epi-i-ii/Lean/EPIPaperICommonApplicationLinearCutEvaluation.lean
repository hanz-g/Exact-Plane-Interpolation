import EPIPaperICommonApplicationNodeChartEvaluation

/-! Use the inverse homogeneous frame at both tangencies. The same section works simultaneously for all linear cuts. -/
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
open SectionCurve (read_fraction parameter parameter_over)
open ProjCoordinates (single standard)
open EPI.Incidence.Coble.PlaneBlowup (ray)
open EPI.Incidence.Coble.Copies (SpecOf)

open EPI.Incidence.Coble.MarkLine (rationalAt valueAt)
open MvPolynomial

open scoped Matrix
open EPI.Elliptic.MarkedCubic (value)

open EPI.Incidence.Marked (FieldOfDefinition point)
open Branch
attribute [local instance] oldProjectiveOver
variable (e : FieldOfDefinition →+* K)
local notation "P₀" => space K 1

open EPI.Elliptic.MarkedCubic (oldJet)

open EPI.Incidence.Coble.SlowContacts (endVector)
variable [CharZero K]

open EPI.Incidence.Marked (opens)
local notation "N₀" => OldNodes.tangentPoint (SlowContacts.separated (opens e))
local notation "B₀" => endVector (point e)

open EPI.ProjNegativeHomogeneousMultiplication EPI.ProjHomogeneousSectionFrame
open EPI.Incidence.Image (vanishAt vanishing wedge)
open EPI.Incidence.Image (linear_vanish)
open MonoidalCategory

def linearCut (w : Fin 2 → K) : (oldTwist K (-1)).obj ⟶ 𝟙_ (space K 1).Modules :=
  negativeHomogeneousMultiplication (graded K 1) (vanishAt w)
    ((mem_homogeneousSubmodule _ _).mpr (linear_vanish w))

def normalSelector (b : Bool) :
    Γ((oldTwist K (-1)).obj,patch (R:=K) 0) :=
  openCoeff (ProjCoordinates.ground K 1) (patch (R:=K) 0) (B₀ b 0) •
    inverseHomogeneousFrame (graded K 1) (MvPolynomial.X (0:Fin 2)) (lin K 0) le_rfl

omit [CharZero K] in
theorem inverse_reads_linear (w : Fin 2 → K) :
    (linearCut w).app (patch (R:=K) 0)
      (inverseHomogeneousFrame (graded K 1) (MvPolynomial.X (0:Fin 2)) (lin K 0) le_rfl) =
    ((binaryChart K 0 1).read (form ⟨vanishAt w,linear_vanish w⟩) : Γ(P₀,patch (R:=K) 0)) := by
  unfold linearCut
  rw [negativeHomogeneousMultiplication_on_inverse_frame,binary_chart_read]
  rfl

theorem read_linear_cut (b : Bool) (w : Fin 2 → K) :
    observed (N₀ b) (node_patch e b) (linearCut w) (normalSelector e b) =
      wedge (B₀ b) w := by
  unfold normalSelector
  rw [observed.smul,trait_coeff _ _ _ (RingHom.id K)
    (by rw [(OldNodes.tangent_cut (SlowContacts.separated (opens e))).ground]
        simp),RingHom.id_apply]
  unfold observed
  rw [inverse_reads_linear,← EPI.Incidence.Image.vanishing]
  simpa only [pow_one] using node_homogeneous e b
    (⟨vanishAt w,linear_vanish w⟩ : BinaryForm K 1)

end
end EPI.Incidence.Coble.TwoWeights.Applications
