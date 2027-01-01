import BiranIINativeSiteTensorReassociation
import EPIActualNativeRegularIdealProductAllFrames
import EPIActualNativePullbackTensorCofinalIso

/-! The actual old weighted line shifted by an actual included
ideal. All factors are named native modules on the same strict
surface; only object isomorphism is needed for the h⁰ formula. -/
namespace BiranII.NativeOldWeightedLineShift
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection EPI.ActualNativeRegularIdealPullback
open EPI.ActualNativeFrameTransport BiranII.NativeSiteTensorReassociation
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_old_weighted_line_shift
    {Z S : Scheme.{u}} (j : S ⟶ Z) (D : S.Modules) (hD : HasNativeCofinalFrames D)
    (H W L : Z.IdealSheafData)
    (hH : RegularPrincipalAroundEveryPoint H) (hW : RegularPrincipalAroundEveryPoint W)
    (hL : L = H * W)
    (eW : (pullback j).obj W.sheaf ≅ (W.comap j).sheaf) :
    Nonempty (siteTensor (siteTensor D ((pullback j).obj H.sheaf)) (W.comap j).sheaf ≅
      siteTensor D ((pullback j).obj L.sheaf)) := by
  let A := (pullback j).obj H.sheaf
  let B := (pullback j).obj W.sheaf
  have hA₀ := ideal_hasNativeCofinalFrames H hH
  have hB₀ := ideal_hasNativeCofinalFrames W hW
  obtain ⟨eA⟩ := actual_native_site_tensor_assoc_of_cofinal_frames D A B hD
    (pullback_hasNativeCofinalFrames j H.sheaf hA₀)
    (pullback_hasNativeCofinalFrames j W.sheaf hB₀)
  obtain ⟨eP⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames j H.sheaf W.sheaf hA₀ hB₀
  obtain ⟨eM,_⟩ := actual_native_regular_ideal_product_iso_on_all_frames H W L hH hW hL
  let eF : siteTensor A B ≅ (pullback j).obj L.sheaf :=
    eP.symm ≪≫ (pullback j).mapIso eM
  let eC : siteTensor (siteTensor D A) (W.comap j).sheaf ≅
      siteTensor (siteTensor D A) B :=
    TauCeti.SheafOfModules.tensorProductCongrRight S.sheaf eW.symm
  exact ⟨eC ≪≫ eA ≪≫
    (TauCeti.SheafOfModules.tensorProductCongrRight S.sheaf (M := D) eF)⟩

theorem actual_native_labelled_weight_increment_product
    {ι : Type v} [Fintype ι] [DecidableEq ι] {Z : Scheme.{u}}
    (J : ι → Z.IdealSheafData) (n : ι → ℕ) (T : Finset ι) :
    (∏ i ∈ Finset.univ, J i ^ n i) * (∏ i ∈ T, J i) =
      ∏ i ∈ Finset.univ, J i ^ (n i + if i ∈ T then 1 else 0) := by
  have hT : (∏ i ∈ T, J i) =
      ∏ i ∈ Finset.univ, J i ^ (if i ∈ T then 1 else 0) := by
    calc
      _ = ∏ i ∈ T, J i ^ (if i ∈ T then 1 else 0) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [ite_eq_left hi,pow_one]
      _ = _ := Finset.prod_subset (Finset.subset_univ T) (by
        intro i _ hi
        rw [ite_eq_right hi,pow_zero])
  rw [hT,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (pow_add (J i) (n i) (if i ∈ T then 1 else 0)).symm

end
end BiranII.NativeOldWeightedLineShift
