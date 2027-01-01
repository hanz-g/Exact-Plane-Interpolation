import EPIActualNativeCoverPairScalar
import EPIPaperISexticOriginalCobleWActualNamedHomHorizontalSectionScalar
import EPIPaperISexticOriginalCobleWActualNamedModelHorizontalSectionScalar

/-! The actual original Hom and named bidegree frame share exactly their literal overlap scalar
on this one family of actual Euler intersections. No new normalized model or h positivity. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d t : ℕ)
private abbrev HF (b : TargetFrames K v p_z d) := originalCobleWActualNamedHomSectionFrames K v p_z d t b
private abbrev MF := originalCobleWActualNamedModelSectionFrames K v p_z d t

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_named_horizontal_pair_scalar
    (b : TargetFrames K v p_z d) (h : OriginalCobleWExplicitTargetTransitions K v p_z d b)
    (a a' l : Ax.{u}) : NativeCoverPairScalar (HF K v p_z d t b) (MF K v p_z d t) (a,l) (a',l) :=
  @nativeCoverPairScalar_intro (W K v) (nativeLinearHomModuleSheaf (A K v t) (B K v d))
    (D K v p_z d t) Cell.{u} (C K v p_z) (HF K v p_z d t b) (MF K v p_z d t) (a,l) (a',l)
    (originalCobleWNamedHorizontalAmbientScalar K v p_z d t a a' l)
    (original_Coble_W_actual_named_Hom_horizontal_section_scalar K v p_z d t b h a a' l)
    (original_Coble_W_actual_named_model_horizontal_section_scalar K v p_z d t a a' l)

end EPIPaperISexticProj.E0AlgebraicSpecialization
