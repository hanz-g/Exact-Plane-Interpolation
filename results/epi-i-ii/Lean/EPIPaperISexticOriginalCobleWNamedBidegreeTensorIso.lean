import EPIPaperISexticOriginalCobleWNamedBidegreeTensorHorizontalPair
import EPIPaperISexticOriginalCobleWNamedBidegreeTensorVerticalPair

/-! Tensor addition of literal named native lines on the same original W
and its genuine Euler cover. Signed horizontal degrees are allowed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame EPI.SchemeNativeCoverFrameCocycle EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z n q
private abbrev F (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
private abbrev TF (n : ℤ) (q : ℕ) (m : ℤ) (r : ℕ) := originalCobleWNamedBidegreeTensorSectionFrames K v p_z n q m r

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_bidegree_tensor_same_ambient_sections
    (n : ℤ) (q : ℕ) (m : ℤ) (r : ℕ) :
    SameNativeFrameTransitions (TF K v p_z n q m r) (F K v p_z (n+m) (q+r)) :=
  @sameNativeFrameTransitions_of_rectangular_pair_scalars (W K v)
    (siteTensor (Dn K v p_z n q) (Dn K v p_z m r)) (Dn K v p_z (n+m) (q+r))
    Ax.{u} Ax.{u} (C K v p_z) (TF K v p_z n q m r) (F K v p_z (n+m) (q+r))
    (mixed K v p_z)
    (original_Coble_W_named_bidegree_tensor_vertical_pair K v p_z n q m r)
    (original_Coble_W_named_bidegree_tensor_horizontal_pair K v p_z n q m r)

def originalCobleWNamedBidegreeTensorIso
    (n : ℤ) (q : ℕ) (m : ℤ) (r : ℕ) :
    siteTensor (Dn K v p_z n q) (Dn K v p_z m r) ≅ Dn K v p_z (n+m) (q+r) :=
  globalFrameIso (TF K v p_z n q m r) (F K v p_z (n+m) (q+r))
    (lift_cover K v p_z) (original_Coble_W_named_bidegree_tensor_same_ambient_sections K v p_z n q m r)

end EPIPaperISexticProj.E0AlgebraicSpecialization
