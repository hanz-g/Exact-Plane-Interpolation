import EPIActualNativeNormalizedProductBranchRefinement
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open EPI.ActualSignedProjPulledFrames EPI.ActualNativeProductFrameReplacement
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
theorem literal_actual_normalized_target_horizontal_has_degree_6d_sub_38q
    {X : Scheme.{u}} {A B : X.Modules} {H T : X.Opens} (d q : ℕ)
    (D : NativeNormalizedProductOverlapData A B H q) (l : T ≤ H)
    (P : NativeSignedPhysicalPairData A T (6*(d : ℤ)-40*(q : ℤ)))
    (hz : (X.homOfLE l).appTop D.ratio = (↑(P.coordinate^(2 : ℤ)) : Γ(T.toScheme,⊤))) :
    (D.upperRefinedFrame l P.upperFrame).hom =
      (O T.toScheme).globalSectionsSmul
        (↑(P.coordinate^(6*(d : ℤ)-38*(q : ℤ))) : Γ(T.toScheme,⊤)) ≫
      (D.lowerRefinedFrame l P.lowerFrame).hom := by
  have h := D.horizontalRefinedTransition l _ P hz
  have he : 6*(d : ℤ)-40*(q : ℤ)+2*(q : ℤ) = 6*(d : ℤ)-38*(q : ℤ) := by ring
  rw [he] at h
  exact h
theorem literal_actual_normalized_target_vertical_keeps_q
    {X : Scheme.{u}} {A B : X.Modules} {H T : X.Opens} (q : ℕ)
    (D : NativeNormalizedProductOverlapData A B H q) (l : T ≤ H)
    (c : O T.toScheme ≅ A.restrict T.ι) (z : (Γ(T.toScheme,⊤))ˣ)
    (hz : (X.homOfLE l).appTop D.ratio = (↑z : Γ(T.toScheme,⊤))) :
    (D.upperRefinedFrame l c).hom =
      (O T.toScheme).globalSectionsSmul (↑(z^q) : Γ(T.toScheme,⊤)) ≫
        (D.lowerRefinedFrame l c).hom := by
  rw [Units.val_pow_eq_pow_val]
  exact D.verticalRefinedTransition l c (↑z) hz
