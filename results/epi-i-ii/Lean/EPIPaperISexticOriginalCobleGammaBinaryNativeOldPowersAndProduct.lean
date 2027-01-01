import EPIPaperISexticOriginalCobleGammaTwistGlobalIso
import EPIActualNativeRegularProductPullbackAtlases

/-! Closed pullback of the actual old exceptional power and the actual
old ideal-times-hyperplane module to the original binary normalization
of Gamma. The comparison respects the native inclusions; no claim
that closed pullback preserves arbitrary image ideals is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev E := originalCobleStrictTransformIsoSource K
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev f := (E K).inv ≫ a K
private abbrev p := originalCobleGluedOldProjection K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D := ((J K).comap (a K)).comap (E K).inv
private abbrev H (d : ℕ) := (pullback (p K)).obj (gammaTargetTwist K d)

private theorem actual_binary_to_original_old_plane :
    f K ≫ p K = literalSexticOriginalToPlane K := by
  let e := E K
  let ν := literalSexticOriginalToPlane K
  exact (Category.assoc e.inv (a K) (p K)).trans
    ((congrArg (fun g => e.inv ≫ g) (original_Coble_Gamma_old_plane_via_actual_binary_source K).symm).trans
      ((Category.assoc e.inv e.hom ν).symm.trans
        ((congrArg (fun g => g ≫ ν) e.inv_hom_id).trans (Category.id_comp ν))))

def originalCobleGammaBinaryNativeOldPlaneTwistIso (d : ℕ) :
    (pullback (f K)).obj (H K d) ≅ gammaBinaryTwist K d :=
  let L := gammaTargetTwist K d
  (pullbackComp (f K) (p K)).app L ≪≫
    (pullbackCongr (actual_binary_to_original_old_plane K)).app L ≪≫
      originalGammaBinaryNativeTwistIso K d

private theorem regular_principal_power {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : RegularPrincipalAroundEveryPoint I) (m : ℕ) :
    RegularPrincipalAroundEveryPoint (I^m) := by
  intro x
  obtain ⟨U,hU,g,hg,he⟩ := h x
  refine ⟨U,hU,g^m,IsRegular.pow m hg,?_⟩
  change (I.ideal U)^m = Ideal.span (Set.singleton (g^m))
  rw [he]
  exact Ideal.span_singleton_pow g m

private theorem old_marked_powers_atlas (m : ℕ) :
    RegularPrincipalAroundEveryPoint ((J K)^m) := by
  intro x
  obtain ⟨V,hV,b,hb⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K x
  exact ⟨V,hV,b^m,(Commute.isRegular_iff (fun r => mul_comm (b^m) r)).mpr (hb m).1,(hb m).2⟩

private theorem binary_old_power_image (m : ℕ) :
    ((J K)^m).comap (f K) = (D K)^m :=
  (comap_pow (J K) (f K) m).trans
    (congrArg (fun I : (Proj (grade K)).IdealSheafData => I^m) (comap_comp (J K) (E K).inv (a K)))

/-- The actual regular-principal atlas on Gamma transports to the
binary normalization by its actual isomorphism. Only this isomorphism
is used flatly; the map of Gamma into the old surface is not assumed flat. -/
private theorem binary_regular_atlas_from_actual_Gamma
    (hD : RegularPrincipalAroundEveryPoint ((J K).comap (a K))) :
    RegularPrincipalAroundEveryPoint (D K) := by
  intro x
  let F := (E K).inv
  let D₀ := (J K).comap (a K)
  obtain ⟨U,hU,g,hg,hP⟩ := hD (F x)
  have hx : x ∈ F ⁻¹ᵁ U.val := (Scheme.Hom.mem_preimage F).mpr hU
  obtain ⟨V,hVA,hV,hVpre⟩ := exists_isAffineOpen_mem_and_subset hx
  let V' : (Proj (grade K)).affineOpens := ⟨V,hVA⟩
  let b := F.appLE U.val V'.val hVpre
  let _ := b.hom.toAlgebra
  have hFlat : Module.Flat Γ(OriginalCobleActualStrictTransform K,U.val) Γ(Proj (grade K),V'.val) :=
    F.flat_appLE U.property V'.property hVpre
  let _ := hFlat
  have hg' : IsSMulRegular Γ(OriginalCobleActualStrictTransform K,U.val) g := hg.left
  have hb : IsSMulRegular Γ(Proj (grade K),V'.val) (b g) := by
    simpa only [RingHom.algebraMap_toAlgebra] using hg'.of_flat (S := Γ(Proj (grade K),V'.val))
  exact ⟨V',hV,b g,(Commute.isRegular_iff (fun r => mul_comm (b g) r)).mpr hb,
    EPI.ActualRegularPrincipalPullback.actual_principal_ideal_comap_on_smaller_affine F D₀ U V' hVpre g hP⟩

theorem originalCobleGammaBinaryNativeOldJPowerIso
    (hD : RegularPrincipalAroundEveryPoint ((J K).comap (a K))) (m : ℕ) :
    ∃ e : (pullback (f K)).obj ((J K)^m).sheaf ≅ ((D K)^m).sheaf,
      e.hom ≫ ((D K)^m).sheafι = nativePulledIncludedIdeal (f K) ((J K)^m) :=
  exists_native_pullback_regular_ideal_iso_of_atlases (f K) ((J K)^m) ((D K)^m)
    (binary_old_power_image K m) (old_marked_powers_atlas K m) (regular_principal_power (D K) (binary_regular_atlas_from_actual_Gamma K hD) m)

theorem originalCobleGammaBinaryNativeOldTwistProductIso
    (hD : RegularPrincipalAroundEveryPoint ((J K).comap (a K))) (d m : ℕ) :
    let E := originalCobleGammaBinaryNativeOldPlaneTwistIso K d
    ∃ e : (pullback (f K)).obj (product ((J K)^m) (H K d)) ≅
        product ((D K)^m) (gammaBinaryTwist K d),
      e.hom ≫ productι ((D K)^m) (gammaBinaryTwist K d) =
        (pullback (f K)).map (productι ((J K)^m) (H K d)) ≫ E.hom := by
  have hH : HasNativeCofinalFrames (H K d) :=
    pullback_hasNativeCofinalFrames (p K) _
      (proj_hasNativeCofinalFrames (planeY K) (planeY_grade K) (originalGammaPlaneChartCover K) (d : ℤ))
  exact exists_native_pullback_regular_product_iso_of_atlases (f K)
    ((J K)^m) ((D K)^m) (binary_old_power_image K m) (old_marked_powers_atlas K m)
    (regular_principal_power (D K) (binary_regular_atlas_from_actual_Gamma K hD) m) (H K d) (gammaBinaryTwist K d) hH
    (originalCobleGammaBinaryNativeOldPlaneTwistIso K d)

end EPIPaperISexticProj.E0AlgebraicSpecialization
