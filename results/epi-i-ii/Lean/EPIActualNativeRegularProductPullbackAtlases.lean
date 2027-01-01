import EPIActualNativeRegularProductPullback
import EPIActualNativeRegularIdealPullbackAtlases
import EPIActualNativeFrameTransport

/-! Actual true cofinal regular-principal charts for the native
ideal-times product comparison. The two original scheme models stay
opaque in later instantiations. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open EPI.ActualOpenDualFrame EPI.ActualNativeRegularIdealPullback
open EPI.ActualRegularPrincipalPullback EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry

namespace EPI.ActualNativeRegularProductPullback
universe u

theorem exists_native_pullback_regular_product_iso_of_atlases
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) (D : X.IdealSheafData)
    (hD : I.comap f = D) (hI : RegularPrincipalAroundEveryPoint I)
    (hR : RegularPrincipalAroundEveryPoint D) (M : Y.Modules) (N : X.Modules)
    (hM : HasNativeCofinalFrames M) (k : (pullback f).obj M ≅ N) :
    ∃ e : (pullback f).obj (product I M) ≅ product D N,
      e.hom ≫ productι D N = (pullback f).map (productι I M) ≫ k.hom := by
  refine exists_native_pullback_regular_product_iso f I D hD M N k ?_
  intro T x
  let y := f x.val
  obtain ⟨U₀,hy,a₀,ha₀,hI₀⟩ := hI y
  obtain ⟨Q,hQ,hyQ,⟨eQ⟩⟩ := hM U₀.val y hy
  obtain ⟨U,hUA,hyU,hUQ⟩ := exists_isAffineOpen_mem_and_subset hyQ
  let U' : Y.affineOpens := ⟨U,hUA⟩
  let hUU : U'.val ≤ U₀.val := hUQ.trans hQ
  let hId : U'.val ≤ (𝟙 Y : Y ⟶ Y) ⁻¹ᵁ U₀.val := hUU
  let a : Γ(Y,U'.val) := (𝟙 Y : Y ⟶ Y).appLE U₀.val U'.val hId a₀
  have hP : I.ideal U' = Ideal.span (Set.singleton a) :=
    (congrArg (fun D : Y.IdealSheafData => D.ideal U') (comap_id I)).symm.trans
      (actual_principal_ideal_comap_on_smaller_affine (𝟙 Y) I U₀ U' hId a₀ hI₀)
  obtain ⟨c,hc,hcI⟩ := regularPrincipal_affine_shrink I U₀ U' hUU a₀ ha₀.left hI₀
  have ha : IsRegular a := regular_of_regular_mem_principal hc
    ((congrArg (fun J : Ideal Γ(Y,U'.val) => c ∈ J) hP).mp hcI)
  let e := restrictNativeFrame M (homOfLE hUQ) eQ
  obtain ⟨V₀,hV₀,b₀,hb₀,hR₀⟩ := hR x.val
  let W := (T ⊓ (f ⁻¹ᵁ U'.val)) ⊓ V₀.val
  have hx : x.val ∈ W := ⟨⟨x.property,(Scheme.Hom.mem_preimage f).mpr hyU⟩,hV₀⟩
  obtain ⟨V,hVA,hV,hVW⟩ := exists_isAffineOpen_mem_and_subset hx
  let V' : X.affineOpens := ⟨V,hVA⟩
  obtain ⟨b,hb,hbD⟩ := regularPrincipal_affine_shrink D V₀ V'
    (hVW.trans inf_le_right) b₀ hb₀.left hR₀
  exact ⟨U',V',hVW.trans (inf_le_left.trans inf_le_left),hV,
    hVW.trans (inf_le_left.trans inf_le_right),a,b,ha,hP,hb,hbD,⟨e⟩⟩

end EPI.ActualNativeRegularProductPullback
