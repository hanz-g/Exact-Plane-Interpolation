import BiranIINativeFiniteClosedMarkedBaseHigherCohomology
import EPISharedNativeOriginalSignedPlaneHigherZero
import BiranIINativeSchemeIsoPullbackCohomology

/-! Actual native selected closed marked ideal line on the original
Option-labelled projective plane. The given w is the actual grounded
scheme isomorphism and Q its literal twisting pullback. The actual
finite marked ideal K and all disjoint supports are retained. -/
namespace BiranII.NativeSelectedOptionPlaneWeightedBaseHigherZero
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeFiniteClosedMarkedBaseHigherCohomology
open BiranII.NativeSchemeIsoPullbackCohomology EPIShared.NativeOriginalSignedPlaneHigherZero
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_native_selected_option_plane_weighted_base_higher_zero
    {k : Type u} [Field k] {E : Scheme.{u}}
    (rE : E ⟶ Spec (CommRingCat.of k))
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso w]
    (hGround : w ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) = rE)
    (degree : ℕ) {ι : Type v} (s : Finset ι)
    (p : ι → (Spec (CommRingCat.of k) ⟶ E))
    (hClosed : ∀ a, IsClosedImmersion (p a))
    (hd : Pairwise (fun a b => Disjoint (((p a).ker).support : Set ↥E)
      (((p b).ker).support : Set ↥E)))
    (weight : ι → ℕ) (K : E.IdealSheafData) (hK : K = ∏ a ∈ s, (p a).ker ^ weight a) :
    let Q := (Scheme.Modules.pullback w).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (degree : ℤ))
    HasNativeCofinalFrames Q →
    ∀ nHigher : ℕ, Subsingleton (Cohomology (siteTensor Q K.sheaf) (nHigher+2)) := by
  intro Q hQ nHigher
  let G := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
  let _ : E.Over (Spec (CommRingCat.of k)) := ⟨rE⟩
  let _ : (Proj G).Over (Spec (CommRingCat.of k)) :=
    ⟨Proj.toSpecCoeff (R := k) G⟩
  let _ : w.IsOver (Spec (CommRingCat.of k)) := ⟨hGround⟩
  let eQ := nativeSchemeIsoPullbackCohomologyEquiv k (asIso w)
    (Proj.twistingSheaf G (degree : ℤ)) Q (Iso.refl _) (nHigher+2)
  have hPlane := actual_original_option_plane_positive_higher_zero k degree nHigher
  have hQzero : Subsingleton (Cohomology Q (nHigher+2)) :=
    ⟨fun x y => eQ.injective (hPlane.elim (eQ x) (eQ y))⟩
  obtain ⟨eK,_hIncl⟩ := actual_native_finite_closed_marked_base_higher_cohomology
    rE s p hClosed hd weight K hK Q hQ nHigher
  exact ⟨fun x y => eK.injective (hQzero.elim (eK x) (eK y))⟩
end
end BiranII.NativeSelectedOptionPlaneWeightedBaseHigherZero
