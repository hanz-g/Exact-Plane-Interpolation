import EPIActualNativeTwoGeneratedReesMarkedAcyclicBasisLiteral
import EPIPaperIActualOriginalFirstNativeRadialRegularPair
import EPIPaperIActualOriginalFirstNativeIntegralCover
import BiranIINativeSelectedVerticalStructure
import BiranIINativeAffineAcyclicChartPullbackAllDegree
import EPISharedNativeOriginalSignedPlaneHOneZero
import EPISharedNativeOriginalSignedPlaneHigherZero

/-! The actual structure module on the exact old first marked blowup
has the same all-degree cohomology as its original polynomial plane.
Its two-generator local Rees charts are precisely the old radial
windows; the affine off-center branch is the original plain open.
No auxiliary marked blowup, new coordinate roster, or generic-fibre
replacement is used. -/
namespace EPI.Incidence.Coble.FirstNormalNativeWeight
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial reesAlgebra
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Copies
open EPI.NativeTwoGeneratedReesStructureAcyclic
open BiranII.NativeSelectedVerticalStructure BiranII.NativeIdealDirectImage
open BiranII.NativeAffineAcyclicChartPullbackAllDegree
open EPIShared.NativeOriginalSignedPlaneHOneZero EPIShared.NativeOriginalSignedPlaneHigherZero
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
private abbrev O (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

theorem actual_original_native_first_structure_all_degree
    (K : Type u) [Field K] (W : Ten → Fin 2 → K) (d : Separated W) (n : ℕ) :
    let _ : (Surface W).Over (SpecOf K) := ⟨family W⟩
    let _ : (Plane K).Over (SpecOf K) := ⟨ProjectiveMarks.base K⟩
    Nonempty (Cohomology (O (Surface W)) n ≃ₗ[K] Cohomology (O (Plane K)) n) := by
  intro oX oY
  let _ : (Surface W).Over (SpecOf K) := oX
  let _ : (Plane K).Over (SpecOf K) := oY
  let p := down W
  let _ : p.IsOver (SpecOf K) := ⟨rfl⟩
  let L := chooseAll d
  let A (i : Ten) := CommRingCat.of (LocalRing (L i))
  let J (i : Ten) : Ideal (A i) := radialIdeal (L i)
  let a (i : Ten) : A i := originalNativeRadialPivots (L i) 0
  let b (i : Ten) : A i := originalNativeRadialPivots (L i) 1
  let u (i : Ten) : Spec (A i) ⟶ Plane K := around (L i)
  let l (i : Ten) : Proj (grade (J i)) ⟶ Surface W := upstairs d (L i)
  let _ : ∀ i, IsOpenImmersion (u i) := fun i => inferInstanceAs (IsOpenImmersion (around (L i)))
  let _ : ∀ i, IsOpenImmersion (l i) := fun i => inferInstanceAs (IsOpenImmersion (upstairs d (L i)))
  have hOff : IsPullback (𝟙 (outside W).toScheme) (plain W) (outside W).ι p :=
    actual_original_native_first_off_cartesian W
  have H (i : Ten) : IsPullback (Proj.toSpecCoeff (grade (J i))) (l i) (u i) p :=
    upstairs_square d (L i)
  have hCov : outside W ⊔ (⨆ i, (u i).opensRange) = ⊤ :=
    actual_original_native_first_all_window_cover W d L
  have ha (i : Ten) : a i ∈ J i := (actual_original_native_radial_window_regular_pair (L i)).1 0
  have hb (i : Ten) : b i ∈ J i := (actual_original_native_radial_window_regular_pair (L i)).1 1
  have hJ (i : Ten) : Ideal.span ({a i,b i} : Set (A i)) = J i :=
    (actual_original_native_radial_window_regular_pair (L i)).2.2.1
  have ha0 (i : Ten) : a i ∈ (A i)⁰ :=
    (actual_original_native_radial_window_regular_pair (L i)).2.2.2.1
  have hb0 (i : Ten) : b i ∈ (A i)⁰ :=
    (actual_original_native_radial_window_regular_pair (L i)).2.2.2.2.1
  have hbar (i : Ten) : Ideal.Quotient.mk (Ideal.span ({a i} : Set (A i))) (b i) ∈
      ((A i) ⧸ Ideal.span ({a i} : Set (A i)))⁰ :=
    (actual_original_native_radial_window_regular_pair (L i)).2.2.2.2.2
  obtain ⟨hBasis,hAcyc⟩ :=
    literal_actual_native_two_generated_marked_structure_acyclic_basis p (outside W) (plain W)
      hOff A J a b ha hb hJ u l H hCov
  have hη : IsIso (nativeStructureDirectImage p) :=
    actual_native_selected_vertical_structure p (outside W) (plain W) hOff
      A J a b ha hb hJ ha0 hb0 hbar u l H hCov
  let _ : IsIso (nativeStructureDirectImage p) := hη
  let eImg : (pushforward p).obj (SheafOfModules.unit (Surface W).ringCatSheaf) ≅
      SheafOfModules.unit (Plane K).ringCatSheaf :=
    (asIso (nativeStructureDirectImage p)).symm
  have hCompare := actual_native_ring_acyclic_basis_all_degree_comparison K p
    _ _ _ hBasis hAcyc eImg n
  exact hCompare

theorem actual_original_native_first_structure_positive_zero
    (K : Type u) [Field K] (W : Ten → Fin 2 → K) (d : Separated W)
    (n : ℕ) (hn : 0 < n) : Subsingleton (Cohomology (O (Surface W)) n) := by
  obtain ⟨e⟩ := actual_original_native_first_structure_all_degree K W d n
  let G := homogeneousSubmodule (Fin 3) K
  have hPlane : Subsingleton (Cohomology (O (Plane K)) n) := by
    apply (Scheme.Modules.subsingleton_cohomology_congr (Proj.unitIsoTwistingSheafZero G) n).mpr
    by_cases h : n = 1
    · subst n
      exact actual_original_signed_plane_HOne_zero K 0
    · obtain ⟨q,rfl⟩ : ∃ q : ℕ, n = q + 2 := ⟨n-2,by omega⟩
      exact actual_original_signed_plane_higher_zero K 0 (by decide) q
  exact ⟨fun x y => e.injective (hPlane.elim (e x) (e y))⟩

end
end EPI.Incidence.Coble.FirstNormalNativeWeight
