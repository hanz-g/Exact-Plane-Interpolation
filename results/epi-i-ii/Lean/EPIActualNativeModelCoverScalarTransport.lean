import EPIPaperISexticOriginalCobleWActualNamedSectionFrames
import EPIPaperISexticOriginalCobleWNamedBidegreeModelOverlap

/-! Actual named model-only ambient section scalar equations. The
same literal vertical z^q and horizontal y^(6d+20t−38q) are defined
once, on the original actual Euler intersections. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.NativeRectangularHomFrame
open EPI.ActualNativeLaurentChartReadback EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d t : ℕ)
private abbrev H (p p' : Cell.{u}) := C K v p_z p ⊓ C K v p_z p'
private abbrev M := nativeLinearHomModuleSheaf (A K v t) (B K v d)
private abbrev e (p : Cell.{u}) := originalCobleWNamedBidegreeCellFrame K v p_z
  (originalCobleWNativeExtendingHomDegree d t) (d/6) p.1.down p.2.down

theorem native_model_cover_on_scalar_of_direct_transition {X : Scheme.{u}} {ι : Type u}
    {c : ι → X.Opens} {M : X.Modules}
    (F : NativeCoverFrames c M) (i j : ι)
    (e₀ : O (c i).toScheme ≅ M.restrict (c i).ι)
    (e₁ : O (c j).toScheme ≅ M.restrict (c j).ι)
    (h₀ : F.frame i = ambientCompatibleFrameSection M (c i) e₀)
    (h₁ : F.frame j = ambientCompatibleFrameSection M (c j) e₁)
    (r : Γ((c i⊓c j).toScheme,⊤))
    (h : (nativeDirectSubopenFrame (show c i⊓c j≤c j from inf_le_right) M e₁).hom =
      (O (c i⊓c j).toScheme).globalSectionsSmul r ≫
        (nativeDirectSubopenFrame (show c i⊓c j≤c i from inf_le_left) M e₀).hom) :
    F.on j (c i⊓c j) inf_le_right = (c i⊓c j).topIso.hom r • F.on i (c i⊓c j) inf_le_left := by
  let U := c i⊓c j
  let l₀ : U≤c i := inf_le_left
  let l₁ : U≤c j := inf_le_right
  change M.presheaf.map (homOfLE l₁).op (F.frame j) =
    U.topIso.hom r • M.presheaf.map (homOfLE l₀).op (F.frame i)
  rw [h₀,h₁]
  exact native_direct_subopen_frame_transition_as_ambient_sections M l₀ l₁ e₀ e₁ r h


end EPIPaperISexticProj.E0AlgebraicSpecialization
