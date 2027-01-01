import EPIPaperISexticOriginalCobleDVRSecondAffineReesIntegral
import EPIActualOpenCoverIntegral

/-! Integral total scheme of the actual original second Rees family.
Two nonempty original affine bases intersect in the first integral
family; the actual common smaller Rees chart meets both images. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace BiranII
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev C := (originalCobleDVRSecondGlobalReesData K v).cover

private theorem actual_two_second_affine_images_meet
    (U V : (F K v).affineOpens) (u : F K v) (hu : u ∈ U.val) (z : F K v) (hz : z ∈ V.val) :
    ∃ a : OriginalCobleDVRSecondNativeAffineRees K v U,
      ∃ b : OriginalCobleDVRSecondNativeAffineRees K v V,
        originalCobleDVRSecondGlobalReesChart K v V b =
          originalCobleDVRSecondGlobalReesChart K v U a := by
  let _ : IsIntegral (F K v) := originalCobleDVRFirstGlued_isIntegral K v
  have hd : Dense (V.val : Set (F K v)) := V.val.isOpen.dense ⟨z,hz⟩
  obtain ⟨w,hw⟩ := hd.inter_open_nonempty U.val U.val.isOpen ⟨u,hu⟩
  have hw' : w ∈ U.val ⊓ V.val := hw
  obtain ⟨W₀,hWa,hwW,hW⟩ := exists_isAffineOpen_mem_and_subset hw'
  let W : (F K v).affineOpens := ⟨W₀,hWa⟩
  let _ : IsIntegral (OriginalCobleDVRSecondNativeAffineRees K v W) :=
    originalCobleDVRSecondNativeAffineRees_integral K v W w hwW
  obtain ⟨b⟩ := (inferInstance : Nonempty (OriginalCobleDVRSecondNativeAffineRees K v W))
  let f : W ⟶ U := homOfLE (hW.trans inf_le_left)
  let g : W ⟶ V := homOfLE (hW.trans inf_le_right)
  let D := (originalCobleDVRSecondGlobalReesData K v).functor
  let jU := originalCobleDVRSecondGlobalReesChart K v U
  let jV := originalCobleDVRSecondGlobalReesChart K v V
  have hf : D.map f ≫ jU = colimit.ι D W := colimit.w D f
  have hg : D.map g ≫ jV = colimit.ι D W := colimit.w D g
  have h : D.map g ≫ jV = D.map f ≫ jU := hg.trans hf.symm
  exact ⟨D.map f b,D.map g b,
    (Scheme.Hom.comp_apply (D.map g) jV b).symm.trans
      ((congrArg (fun k : OriginalCobleDVRSecondNativeAffineRees K v W ⟶ X K v => k b) h).trans
        (Scheme.Hom.comp_apply (D.map f) jU b))⟩

theorem originalCobleDVRSecondGlobalRees_isIntegral : IsIntegral (X K v) := by
  let _ : IsIntegral (F K v) := originalCobleDVRFirstGlued_isIntegral K v
  obtain ⟨y⟩ := (inferInstance : Nonempty (F K v))
  obtain ⟨V₀,hVa,hyV,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  let V : (F K v).affineOpens := ⟨V₀,hVa⟩
  let _ : IsIntegral (OriginalCobleDVRSecondNativeAffineRees K v V) :=
    originalCobleDVRSecondNativeAffineRees_integral K v V y hyV
  have hV : Nonempty ((C K v).X V) := inferInstanceAs (Nonempty (OriginalCobleDVRSecondNativeAffineRees K v V))
  have hLocal (U : (C K v).I₀) (hU : Nonempty ((C K v).X U)) :
      IsIntegral ((C K v).X U) := by
    obtain ⟨z⟩ := hU
    let u : U.val := originalCobleDVRSecondNativeAffineReesToOpen K v U z
    exact originalCobleDVRSecondNativeAffineRees_integral K v U u.val u.property
  refine EPI.ActualOpenCoverIntegral.integral_of_reference_open_cover (C K v) hLocal V hV ?_
  intro U hU
  obtain ⟨z⟩ := hU
  let u : U.val := originalCobleDVRSecondNativeAffineReesToOpen K v U z
  obtain ⟨a,b,h⟩ := actual_two_second_affine_images_meet K v U V u.val u.property y hyV
  let _ : IsOpenImmersion ((C K v).f V) := (C K v).map_prop V
  exact ⟨a,Scheme.Hom.mem_opensRange.mpr ⟨b,h⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
