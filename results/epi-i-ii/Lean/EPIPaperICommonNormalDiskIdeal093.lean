import EPINativeIdealProductLayerPullback
import EPIPaperIBridgeComparisonOldQuotientAfterPullback

/-! Paper I, Section 2. The natural conormal comparison when the ambient ideal is contained in
the square of the curve ideal. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.NativeIdealProductLayerPullback TwoWeights.BridgeComparison
open scoped AlgebraicGeometry
universe u
variable {X Z Y C : Scheme.{u}}

section
/-! An ideal contained in the square gives zero on the conormal along any closed presentation. -/
variable (f : C ⟶ X) [IsClosedImmersion f] (I : X.IdealSheafData)

/-- The actual pullback of the product inclusion vanishes, also for
a noncanonical presentation of the closed subscheme. -/
theorem product_zero (h : f.ker * I ≤ I) :
    (Scheme.Modules.pullback f).map ((f.ker * I).sheafHomOfLE h) = 0 := by
  let a := (f.ker * I).sheafHomOfLE h
  let b := pullbackPushforwardAdjunction f
  apply (b.homEquiv _ _).injective
  rw [transpose_zero,Adjunction.homEquiv_unit]
  change b.unit.app _ ≫ ((pushforward f).map ((Scheme.Modules.pullback f).map a)) = 0
  rw [← Functor.comp_map,← b.unit.naturality]
  change a ≫ (pullbackPushforwardAdjunction f).unit.app I.sheaf = 0
  rw [← actual_native_ideal_product_layer_pullback_iso_π f I h,← Category.assoc,
    cokernel.condition,zero_comp]

theorem smaller_zero (K : X.IdealSheafData) (u : K ≤ I) (w : K ≤ f.ker * I) :
    (Scheme.Modules.pullback f).map (K.sheafHomOfLE u) = 0 := by
  have h : f.ker * I ≤ I := mul_le_of_le_one_left bot_le le_top
  rw [← K.sheafHomOfLE_comp w h,Functor.map_comp,product_zero,comp_zero]
end

section
/-! Canonical conormal comparison for any first-order neighbourhood of a closed immersion. -/
variable (i : C ⟶ Y) (k : Y ⟶ X) (I : X.IdealSheafData)

/-- The natural map, with no arbitrary identification of the middle terms. -/
def compareIdeal :
    (Scheme.Modules.pullback (i ≫ k)).obj I.sheaf ⟶ (Scheme.Modules.pullback i).obj (I.comap k).sheaf :=
  (pullbackComp i k).inv.app I.sheaf ≫ (Scheme.Modules.pullback i).map (I.pullbackSheafHom k)

theorem compare_ideal_iso [IsClosedImmersion i] [IsClosedImmersion k]
    (h : k.ker ≤ (i ≫ k).ker * I) : IsIso (compareIdeal i k I) := by
  have u : k.ker ≤ I := h.trans (mul_le_of_le_one_left bot_le le_top)
  obtain ⟨r,e⟩ := seam_factor k I u i (𝟙 _) (by
    rw [smaller_zero (i ≫ k) I k.ker u h,zero_comp])
  have inv : compareIdeal i k I ≫ r = 𝟙 _ := by
    rw [compareIdeal,Category.assoc,e,Category.comp_id,Iso.inv_hom_id_app]
  have m : Mono (compareIdeal i k I) := mono_of_mono_fac inv
  have p : Epi (compareIdeal i k I) := by unfold compareIdeal; infer_instance
  exact isIso_of_mono_of_epi _

/-- A closed subscheme whose defining ideal is second order along the
curve does not change the conormal of that curve. -/
def conormalTrim [IsClosedImmersion i] [IsClosedImmersion k]
    (h : k.ker ≤ (i ≫ k).ker ^ 2) :
    (Scheme.Modules.pullback (i ≫ k)).obj (i ≫ k).ker.sheaf ≅ (Scheme.Modules.pullback i).obj i.ker.sheaf := by
  have := compare_ideal_iso i k (i ≫ k).ker (by rw [← pow_two]; exact h)
  exact asIso (compareIdeal i k (i ≫ k).ker) ≪≫
    (Scheme.Modules.pullback i).mapIso (eqToIso (congrArg (fun L : Y.IdealSheafData => L.sheaf)
      (Scheme.Hom.comap_ker_comp_of_isClosedImmersion i k)))
end

end
end EPI.Incidence.Coble.NormalPencil
