import EPIPaperISexticOriginalCobleWCanonicalActualEulerPhysicalAtlas
import EPIPaperISexticOriginalCobleWActualEulerHorizontalForwardEdge
import EPIPaperISexticOriginalCobleWActualHorizontalEdgeCompletion

/-! All horizontal edges of the actual globally glued original W
target frame family. Bind the strict p_z's actual Gamma_A map and
chosen finite/reciprocal row ancestry, then reverse and diagonal on
the same model unit. No hypotheses on external chart geometry. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev S (d : ℕ) := originalCobleWCanonicalActualEulerPhysicalAtlas K d
private abbrev c (i : Fin 2) (a : Ax.{u}) : Cell.{u} := (ULift.up i,a)
private abbrev H (i j : Fin 2) (a : Ax.{u}) := C K (v K) (z K) (c i a)⊓C K (v K) (z K) (c j a)
private abbrev U (d : ℕ) (i j : Fin 2) (a : Ax.{u}) : Γ((H K i j a).toScheme,⊤) :=
  ↑(originalCobleWNamedBidegreeModelHorizontalUnit K (v K) (z K) i j a.down ^
    (6*(d : ℤ)-38*((d/6 : ℕ) : ℤ)))
private abbrev R (d : ℕ) (i j : Fin 2) (a : Ax.{u}) :=
  OriginalCobleWNativePhysicalEdgeReadback K (v K) (z K) d (S K d).ι (S K d).L (c i a) (c j a) (U K d i j a)

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_canonical_horizontal_forward (d : ℕ) (a : Ax.{u}) :
    R K d 1 0 a :=
  original_Coble_W_actual_Euler_horizontal_forward_edge_readback K (originalCobleDVRActualEulerChosenFrame K)
    (originalCobleDVRActualEulerChosenFiniteOrdered K) (originalCobleDVRActualEulerChosenReciprocalOrdered K)
    (z K) d (originalCobleDVRSecondActualEulerProjection_GammaA K) a

theorem original_Coble_W_actual_canonical_horizontal_all_edges
    (d : ℕ) (a : Ax.{u}) (i j : Fin 2) : R K d i j a :=
  original_Coble_W_native_actual_horizontal_all_edges_from_forward K (v K) (z K) d
    (S K d) (original_Coble_W_actual_canonical_horizontal_forward K d) a i j

end EPIPaperISexticProj.E0AlgebraicSpecialization
