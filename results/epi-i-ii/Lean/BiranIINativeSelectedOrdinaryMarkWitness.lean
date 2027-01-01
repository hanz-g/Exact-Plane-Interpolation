import BiranIIOriginalOrdinaryInnerPlaneMarkedRoster

/-! Select only ordinary chart witnesses for the already fixed physical
selected marks. The actual direction coordinates are injective by the
genuine marked closed subschemes and the exact canonical chart readback. -/
namespace BiranII.NativeSelectedOrdinaryMarkWitness
open AlgebraicGeometry CategoryTheory
open BiranII.OriginalOrdinaryInnerPlaneMarkedRoster
open BiranII.OriginalTauFirstPlaneLabels EPIOneMarkedRees
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_selected_mark_coordinates_injective
    (k : Type u) [Field k] {E : Scheme.{u}}
    (wPlane : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso wPlane]
    {ν : Type w} (points : ν → k × k)
    (mSel : ν → (Spec (CommRingCat.of k) ⟶ E))
    (hClosed : ∀ a, IsClosedImmersion (mSel a))
    (hDisj : Pairwise (fun a b => Disjoint (((mSel a).ker).support : Set ↥E)
      (((mSel b).ker).support : Set ↥E)))
    (hm : ∀ a, mSel a ≫ (wPlane ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (points a)))) ≫ xZeroParameterization k) :
    Function.Injective points := by
  let _ : ∀ a, IsClosedImmersion (mSel a) := hClosed
  intro a b hab
  have he : mSel a ≫ (wPlane ≫ (tauFirstPlaneIso k).hom) =
      mSel b ≫ (wPlane ≫ (tauFirstPlaneIso k).hom) := by
    rw [hm a,hm b,hab]
  let _ : IsIso (wPlane ≫ (tauFirstPlaneIso k).hom) := inferInstance
  have hh : mSel a = mSel b := (cancel_mono _).mp he
  by_contra hne
  have ha : mSel a (⊥ : PrimeSpectrum k) ∈ (((mSel a).ker).support : Set ↥E) := by
    rw [Scheme.Hom.support_ker,(mSel a).isClosedEmbedding.isClosed_range.closure_eq]
    exact ⟨_,rfl⟩
  have hb : mSel a (⊥ : PrimeSpectrum k) ∈ (((mSel b).ker).support : Set ↥E) := by
    rw [← hh]
    exact ha
  exact Set.disjoint_left.mp (hDisj hne) ha hb

theorem actual_native_selected_ordinary_mark_witness
    (k : Type u) [Field k] [Infinite k] {E : Scheme.{u}}
    (wPlane : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso wPlane]
    {ν : Type w} (points : ν → k × k)
    (mSel : ν → (Spec (CommRingCat.of k) ⟶ E))
    (hClosed : ∀ a, IsClosedImmersion (mSel a))
    (hDisj : Pairwise (fun a b => Disjoint (((mSel a).ker).support : Set ↥E)
      (((mSel b).ker).support : Set ↥E)))
    (hm : ∀ a, mSel a ≫ (wPlane ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (points a)))) ≫ xZeroParameterization k)
    (s : Finset ν) (weights : ν → ℕ) (degree : ℕ) :
    OrdinaryInnerPlaneMarkedWitness k (fun a : s => points a.val) (fun a : s => weights a.val) degree := by
  have hinj := actual_native_selected_mark_coordinates_injective k wPlane points mSel hClosed hDisj hm
  exact actual_original_ordinary_inner_plane_marked_witness k (fun a : s => points a.val)
    (fun a : s => weights a.val) degree (hinj.comp Subtype.val_injective)

end
end BiranII.NativeSelectedOrdinaryMarkWitness
