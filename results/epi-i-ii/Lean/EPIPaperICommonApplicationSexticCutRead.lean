import EPIPaperICommonApplicationSexticBinaryEndpoints
import EPIProjPoweredDenominatorSection

/-! One section reads all negative degree-d homogeneous cuts at the two ends -/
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


open EPI.Incidence.Marked (opens)

open EPI.ProjNegativeHomogeneousMultiplication EPI.ProjHomogeneousSectionFrame
open EPI.Incidence.Image (vanishAt vanishing wedge)
open EPI.Incidence.Image (linear_vanish)
open MonoidalCategory

open EPI.Incidence.Coble.FirstNormalNativeLine
open HomogeneousLocalization
open EPI.Incidence.Coble.FastCurve (indexOf)
local notation "axis" => actualOriginalPairZeroEndpointAxis
local notation "endB" => actualOriginalPairZeroBinaryEndpoint K e
def binaryCut (F : BinaryForm K d) :
    (oldTwist K (-(d:ℤ))).obj ⟶ 𝟙_ (space K 1).Modules :=
  negativeHomogeneousMultiplication (graded K 1) F.val F.property

theorem axis_power (i : Fin 2) (d : ℕ) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) K)^d ∈ graded K 1 d := by
  simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using SetLike.pow_mem_graded d (lin K i)

theorem axis_patch_power (i : Fin 2) (d : ℕ) :
    patch (R:=K) i ≤ Proj.basicOpen (graded K 1) (MvPolynomial.X i ^ d) :=
  fun x hx hn => hx (x.isPrime.mem_of_pow_mem d hn)

def inverseAxis (i : Fin 2) (d : ℕ) :
    Γ((oldTwist K (-(d:ℤ))).obj,patch (R:=K) i) :=
  inverseHomogeneousFrame (graded K 1) (MvPolynomial.X i ^ d) (axis_power i d)
    (axis_patch_power i d)

theorem inverse_reads_binary (i : Fin 2) (F : BinaryForm K d) :
    (binaryCut F).app _ (inverseAxis i d) =
      ((binaryChart K i d).read (form F) : Γ(P₀,patch (R:=K) i)) := by
  unfold binaryCut inverseAxis
  rw [negativeHomogeneousMultiplication_on_inverse_frame,binary_chart_read]
  refine (actual_powered_denominator_section (graded K 1) (lin K i) (axis_power i d)
    F.property _ (axis_patch_power i d) le_rfl).trans ?_
  rfl

theorem read_binary_cut (b : Bool) (F : BinaryForm K d) :
    observed (endB b) (endpoint_patch e b) (binaryCut F) (inverseAxis (axis b) d) =
      eval (Image.branch (point e) (none,b)) F.val := by
  unfold observed
  rw [inverse_reads_binary]
  exact endpoint_homogeneous e b F

end
end EPI.Incidence.Coble.TwoWeights.Applications
