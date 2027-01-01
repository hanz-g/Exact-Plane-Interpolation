import EPIPaperISexticOriginalCobleWActualNamedHomVerticalSectionScalar

/-! Actual native Hom-only horizontal section equation, exact unit quotient. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.NativeRectangularHomFrame
open EPI.ActualNativeLaurentChartReadback EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d t : ℕ)
private abbrev H (p p' : Cell.{u}) := C K v p_z p ⊓ C K v p_z p'
private abbrev M := nativeLinearHomModuleSheaf (A K v t) (B K v d)
private abbrev e (p : Cell.{u}) := originalCobleWNamedBidegreeCellFrame K v p_z
  (originalCobleWNativeExtendingHomDegree d t) (d/6) p.1.down p.2.down

private theorem horizontal_units_quotient {S : Type u} [CommRing S] (y : Sˣ) :
    (y^(-((20*t : ℕ) : ℤ)))⁻¹*y^(6*(d : ℤ)-38*((d/6 : ℕ) : ℤ)) =
      y^(originalCobleWNativeExtendingHomDegree d t) := by
  rw [← zpow_neg, ← zpow_add]
  apply congrArg (fun n : ℤ => y^n)
  dsimp [originalCobleWNativeExtendingHomDegree]
  ring

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_named_Hom_horizontal_section_scalar
    (b : TargetFrames K v p_z d) (h : OriginalCobleWExplicitTargetTransitions K v p_z d b)
    (a a' l : Ax.{u}) :
    let U := H K v p_z (a,l) (a',l)
    (originalCobleWActualNamedHomSectionFrames K v p_z d t b).on (a',l) U inf_le_right =
      originalCobleWNamedHorizontalAmbientScalar K v p_z d t a a' l • (originalCobleWActualNamedHomSectionFrames K v p_z d t b).on (a,l) U inf_le_left := by
  let y := originalCobleWNamedBidegreeModelHorizontalUnit K v p_z a.down a'.down l.down
  exact native_cover_Hom_on_scalar_of_transition
    (X := W K v) (c := C K v p_z) (A := A K v t) (B := B K v d)
    (originalCobleWActualNamedHomSectionFrames K v p_z d t b) (a,l) (a',l)
    (sourceFrame K v p_z t (a,l)) (sourceFrame K v p_z t (a',l))
    (b (a,l)) (b (a',l))
    (original_Coble_W_actual_named_Hom_section_frame_value K v p_z d t b (a,l))
    (original_Coble_W_actual_named_Hom_section_frame_value K v p_z d t b (a',l))
    (y^(-((20*t : ℕ) : ℤ))) (y^(6*(d : ℤ)-38*((d/6 : ℕ) : ℤ)))
    (y^(originalCobleWNativeExtendingHomDegree d t))
    (original_Coble_W_canonical_source_horizontal_edge K v p_z t a a' l) (h.horizontal a a' l)
    (horizontal_units_quotient d t y)

end EPIPaperISexticProj.E0AlgebraicSpecialization
