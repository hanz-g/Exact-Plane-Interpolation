import EPIPaperISexticOriginalCobleDVRSecondActualOldGPairPreimage
import EPIPaperISexticOriginalCobleDVRSecondGlobalNativeGeneratorReadback

/-! Exact equality of the named physical principal open and the
range of its true global degree-one arrow. On a genuine old pair
this gives the very original affine old open after pullback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

local instance actual_degreeOne_native_open
    (U : (originalCobleDVRFirstGlued K v).affineOpens)
    (t : actualReesIndex ((originalCobleDVRSecondCenter K v).ideal U)) :
    IsOpenImmersion (originalCobleDVRSecondGlobalDegreeOneArrow K v U t) :=
  @IsOpenImmersion.comp _ _ _
    (ambientNativeChartArrow ((originalCobleDVRSecondCenter K v).ideal U) t)
    (originalCobleDVRSecondGlobalReesChart K v U)
    (nativeAmbientChart_isOpenImmersion ((originalCobleDVRSecondCenter K v).ideal U) t)
    (originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U)

theorem originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range
    (U : (originalCobleDVRFirstGlued K v).affineOpens)
    (t : actualReesIndex ((originalCobleDVRSecondCenter K v).ideal U)) :
    (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val =
      (originalCobleDVRSecondGlobalDegreeOneArrow K v U t).opensRange := by
  let J := (originalCobleDVRSecondCenter K v).ideal U
  let N := ambientNativeChartArrow J t
  let a := originalCobleDVRSecondGlobalReesChart K v U
  let _ : IsOpenImmersion N := nativeAmbientChart_isOpenImmersion J t
  let _ : IsOpenImmersion a := originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U
  let T := nativeExceptionalPowerActualChartOpen J t
  let V := originalCobleDVRSecondGlobalPrincipalOpen K v U t
  have hT : T = N.opensRange := N.image_top_eq_opensRange
  change a ''ᵁ T = (N ≫ a).opensRange
  apply Opens.ext
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨z,rfl⟩ := Scheme.Hom.mem_opensRange.mp (hT.le hy)
    exact Scheme.Hom.mem_opensRange.mpr ⟨z,Scheme.Hom.comp_apply N a z⟩
  · intro hx
    obtain ⟨z,rfl⟩ := Scheme.Hom.mem_opensRange.mp hx
    exact ⟨N z,hT.ge (Scheme.Hom.mem_opensRange.mpr ⟨z,rfl⟩),(Scheme.Hom.comp_apply N a z).symm⟩

theorem originalCobleDVRSecondGlobalPrincipalOpen_old_g_preimage
    (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    (originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToGlobal K v) ⁻¹ᵁ
      (originalCobleDVRSecondGlobalPrincipalOpen K v r.U r.tg).val =
        (originalCobleDVRSecondAffineOldOpen K v r.U).val := by
  exact (congrArg
    (fun T => (originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToGlobal K v) ⁻¹ᵁ T)
    (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K v r.U r.tg)).trans
      (original_coble_actual_old_preimage_of_g_pair_is_original_old_open K v r)

end EPIPaperISexticProj.E0AlgebraicSpecialization
