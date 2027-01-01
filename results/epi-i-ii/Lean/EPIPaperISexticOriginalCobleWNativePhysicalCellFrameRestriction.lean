import EPIPaperISexticOriginalCobleWNativePhysicalCellFrameData

/-! The normalized target frame on a true physical Euler-cell
subopen restricts to the same native row with the same canonical
horizontal ambient normalization on every smaller physical open. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII AlgebraicGeometry.Scheme.Modules
open EPIPaperISexticProj OriginalWNativeHomGeometry
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativeLaurentChartReadback EPI.ActualNativeSectionSubopenFrame EPI.ActualNativeProductFrameReplacement EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (r : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U r).val
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
private abbrev M (d q : ℕ) := originalCobleDVRSecondExtendingAmbient K v d q
private abbrev L (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev MW (d q : ℕ) := (pullback (w K v)).obj ((pullback (c K v)).obj (M K v d q))
private abbrev BW (d q : ℕ) := (pullback (w K v)).obj ((pullback (c K v)).obj (L K v d q))

set_option maxRecDepth 1600 in
theorem original_Coble_W_native_target_physical_frame_restrict_open
    (U : (F K v).affineOpens) (r : actualReesIndex (I K v U)) (d q : ℕ)
    (e : O (V K v U r).toScheme ≅ (M K v d q).restrict (V K v U r).ι)
    (b : OriginalCobleNativeExtendingProductSection K v U r d q e)
    (S T : (W K v).Opens) (hS : S≤(f K v) ⁻¹ᵁ V K v U r) (hT : T≤S)
    (a : O S.toScheme ≅ (MW K v d q).restrict S.ι) :
    restrictNativeFrame (BW K v d q) (homOfLE hT)
      (originalCobleWNativeTargetFrameOnPhysicalOpen K v U r d q e b S hS a) =
      originalCobleWNativeTargetFrameOnPhysicalOpen K v U r d q e b T (hT.trans hS)
        (restrictNativeFrame (MW K v d q) (homOfLE hT) a) := by
  let A := originalCobleDVRSecondW_ambient_raw_frame K v d q (V K v U r) e
  let B' := originalCobleDVRSecondW_target_frame_via_ambient K v d q (V K v U r)
      (frameIso (L K v d q) (V K v U r) b.value b.basis)
  let Aₛ := restrictNativeFrame (MW K v d q) (homOfLE hS) A
  let Bₛ := restrictNativeFrame (BW K v d q) (homOfLE hS) B'
  exact (actual_native_product_frame_replacement_restrict (homOfLE hT) Aₛ a Bₛ).trans
    (congrArg₂ (fun x y => replaceNativeProductHorizontalFrame x
      (restrictNativeFrame (MW K v d q) (homOfLE hT) a) y)
      (actual_over_site_frame_restrict_nested (MW K v d q) hT hS A)
      (actual_over_site_frame_restrict_nested (BW K v d q) hT hS B'))

set_option maxRecDepth 1600 in
theorem original_Coble_W_native_physical_cell_frame_restrict
    (p_z : W K v ⟶ Proj (grade K)) (d : ℕ) (p : Cell.{u})
    (A : OriginalCobleWNativePhysicalCellFrameData K v p_z d p)
    (S : (W K v).Opens) (hS : S≤A.physical) :
    restrictNativeFrame (B K v d) (homOfLE hS)
      (originalCobleWNativePhysicalCellFrame K v p_z d p A) =
      originalCobleWNativeTargetFrameOnPhysicalOpen K v A.affine A.index d (d/6)
        A.ambient A.included S (hS.trans A.inNative)
        (originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d (d/6) p.1.down S
          ((hS.trans A.inCell).trans inf_le_left)) := by
  let h := A.inCell.trans inf_le_left
  let a := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d (d/6) p.1.down A.physical h
  have ha : restrictNativeFrame (MW K v d (d/6)) (homOfLE hS) a =
      originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d (d/6) p.1.down S
        ((hS.trans A.inCell).trans inf_le_left) :=
    actual_over_site_frame_restrict_nested (MW K v d (d/6)) hS h
      (originalCobleDVRSecondWNativeSignedAmbientFrame K v d (d/6) p.1.down
        (Proj.basicOpen (grade K) (MvPolynomial.X p.1.down)) le_rfl)
  exact (original_Coble_W_native_target_physical_frame_restrict_open K v A.affine A.index d (d/6)
    A.ambient A.included A.physical S A.inNative hS a).trans
      (congrArg (originalCobleWNativeTargetFrameOnPhysicalOpen K v A.affine A.index d (d/6)
        A.ambient A.included S (hS.trans A.inNative)) ha)

end EPIPaperISexticProj.E0AlgebraicSpecialization
