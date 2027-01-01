import EPIPaperISexticOriginalCobleWActualNamedModelScalarData
import EPIPaperISexticOriginalCobleWExplicitTargetTransitions

/-! Actual native Hom-only vertical section equation, no model frame reduction. -/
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
/-- Transport the strict actual native Hom frame quotient to any
chosen section-frame family whose fields are the same generators.
All manipulations occur before specializing the large geometric data. -/
theorem native_cover_Hom_on_scalar_of_transition
    {X : Scheme.{u}} {ι : Type u} {c : ι → X.Opens} {A B : X.Modules}
    (F : NativeCoverFrames c (nativeLinearHomModuleSheaf A B)) (i j : ι)
    (a₀ : O (c i).toScheme ≅ A.restrict (c i).ι)
    (a₁ : O (c j).toScheme ≅ A.restrict (c j).ι)
    (b₀ : O (c i).toScheme ≅ B.restrict (c i).ι)
    (b₁ : O (c j).toScheme ≅ B.restrict (c j).ι)
    (h₀ : F.frame i = nativeLinearHomFrameSection A B (c i) a₀ b₀)
    (h₁ : F.frame j = nativeLinearHomFrameSection A B (c j) a₁ b₁)
    (u v w : (Γ((c i⊓c j).toScheme,⊤))ˣ)
    (ha : (restrictNativeFrame A (homOfLE (show c i⊓c j≤c j from inf_le_right)) a₁).hom =
      (O (c i⊓c j).toScheme).globalSectionsSmul
        (↑u : Γ((c i⊓c j).toScheme,⊤)) ≫
      (restrictNativeFrame A (homOfLE (show c i⊓c j≤c i from inf_le_left)) a₀).hom)
    (hb : (restrictNativeFrame B (homOfLE (show c i⊓c j≤c j from inf_le_right)) b₁).hom =
      (O (c i⊓c j).toScheme).globalSectionsSmul
        (↑v : Γ((c i⊓c j).toScheme,⊤)) ≫
      (restrictNativeFrame B (homOfLE (show c i⊓c j≤c i from inf_le_left)) b₀).hom)
    (hQ : u⁻¹*v=w) :
    F.on j (c i⊓c j) inf_le_right =
      (c i⊓c j).topIso.hom (↑w : Γ((c i⊓c j).toScheme,⊤)) • F.on i (c i⊓c j) inf_le_left := by
  let U := c i⊓c j
  let j₀ : U ⟶ c i := homOfLE inf_le_left
  let j₁ : U ⟶ c j := homOfLE inf_le_right
  let M := nativeLinearHomModuleSheaf A B
  have h := native_linearHom_ambient_frame_transition_quotient A B j₀ j₁ a₀ a₁ b₀ b₁ u v ha hb
  rw [hQ] at h
  change M.presheaf.map j₁.op (F.frame j) =
    U.topIso.hom (↑w : Γ(U.toScheme,⊤)) • M.presheaf.map j₀.op (F.frame i)
  rw [h₀,h₁]
  exact h

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_named_Hom_vertical_section_scalar
    (b : TargetFrames K v p_z d) (h : OriginalCobleWExplicitTargetTransitions K v p_z d b)
    (a k l : Ax.{u}) :
    let U := H K v p_z (a,k) (a,l)
    (originalCobleWActualNamedHomSectionFrames K v p_z d t b).on (a,l) U inf_le_right =
      originalCobleWNamedVerticalAmbientScalar K v p_z d a k l • (originalCobleWActualNamedHomSectionFrames K v p_z d t b).on (a,k) U inf_le_left := by
  let y := originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down k.down l.down
  exact native_cover_Hom_on_scalar_of_transition
    (X := W K v) (c := C K v p_z) (A := A K v t) (B := B K v d)
    (originalCobleWActualNamedHomSectionFrames K v p_z d t b) (a,k) (a,l)
    (sourceFrame K v p_z t (a,k)) (sourceFrame K v p_z t (a,l))
    (b (a,k)) (b (a,l))
    (original_Coble_W_actual_named_Hom_section_frame_value K v p_z d t b (a,k))
    (original_Coble_W_actual_named_Hom_section_frame_value K v p_z d t b (a,l))
    1 (y^(d/6)) (y^(d/6))
    (original_Coble_W_canonical_source_vertical_edge K v p_z t a k l) (h.vertical a k l)
    (by rw [inv_one,one_mul])

end EPIPaperISexticProj.E0AlgebraicSpecialization
