import EPIPaperISexticOriginalCobleWNativeHomSameAmbientPairTransitions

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

/- The same original A_t,B_d and actual named O(6d+20t−38q,q),
on the same real Euler cover. All scalar transitions already strict. -/
set_option maxRecDepth 1600 in
def originalCobleWNativeHomIsoCanonicalNamedBidegree_from_explicit_target_transitions
    (b : TargetFrames K v p_z d) (h : OriginalCobleWExplicitTargetTransitions K v p_z d b) :
    nativeLinearHomModuleSheaf (A K v t) (B K v d) ≅ D K v p_z d t :=
  globalFrameIso (HF K v p_z d t b) (MF K v p_z d t)
    (lift_cover K v p_z) (original_Coble_W_native_Hom_explicit_target_transitions_same_ambient_sections K v p_z d t b h)

end EPIPaperISexticProj.E0AlgebraicSpecialization
