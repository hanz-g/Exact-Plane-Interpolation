import EPIPaperIActualOriginalFirstNativeWeightComap
import EPIPaperIActualOriginalFirstNativeRadialRegularPair
import EPIPaperIActualOriginalFirstNativeIntegralCover
import BiranIINativeSelectedWeightedIdealDirectImage
/-! Actual weighted direct image on the exact original first marked blowup Surface W, with all actual original ten marks, same native radial Rees windows and original complement. The comparison is compatible with the actual inclusions into the direct image of the structure module. -/
namespace EPI.Incidence.Coble.FirstNormalNativeWeight
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial reesAlgebra
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Copies
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.NativeSelectedWeightedIdealDirectImage BiranII.NativeIdealDirectImage
open scoped AlgebraicGeometry BigOperators nonZeroDivisors
set_option autoImplicit false
universe u

theorem actual_original_first_native_weighted_ideal_direct_image
    (K : Type u) [Field K] (W : Ten → Fin 2 → K) (d : Separated W) (m : Ten → ℕ) :
    let H : (Surface W).IdealSheafData := ExceptionalWeight.weight W m
    let K₀ : (Plane K).IdealSheafData := originalFirstBaseWeight W m
    let p : Surface W ⟶ Plane K := down W
    IsProper p ∧ IsIso (nativeStructureDirectImage p) ∧ H.map p = K₀ ∧
      ∃ e : (pushforward p).obj H.sheaf ≅ K₀.sheaf,
        e.hom ≫ K₀.sheafι ≫ nativeStructureDirectImage p = (pushforward p).map H.sheafι := by
  intro H K₀ p
  let L := chooseAll d
  let A (i : Ten) := CommRingCat.of (LocalRing (L i))
  let J (i : Ten) : Ideal (A i) := radialIdeal (L i)
  let x (i : Ten) : Fin 2 → A i := originalNativeRadialPivots (L i)
  let u (i : Ten) : Spec (A i) ⟶ Plane K := around (L i)
  let l (i : Ten) : Proj (grade (J i)) ⟶ Surface W := upstairs d (L i)
  let _ : ∀ i, IsOpenImmersion (u i) :=
    fun i => inferInstanceAs (IsOpenImmersion (around (L i)))
  let _ : ∀ i, IsOpenImmersion (l i) :=
    fun i => inferInstanceAs (IsOpenImmersion (upstairs d (L i)))
  have hOff : IsPullback (𝟙 (outside W).toScheme) (plain W) (outside W).ι p :=
    actual_original_native_first_off_cartesian W
  have HC (i : Ten) : IsPullback (Proj.toSpecCoeff (grade (J i))) (l i) (u i) p :=
    upstairs_square d (L i)
  have hCov : outside W ⊔ (⨆ i, (u i).opensRange) = ⊤ :=
    actual_original_native_first_all_window_cover W d L
  have hx (i : Ten) (a : Fin 2) : x i a ∈ J i :=
    (actual_original_native_radial_window_regular_pair (L i)).1 a
  have hxJ (i : Ten) : Ideal.span (Set.range (x i)) = J i :=
    (actual_original_native_radial_window_regular_pair (L i)).2.1
  have hJ (i : Ten) : Ideal.span ({x i 0,x i 1} : Set (A i)) = J i :=
    (actual_original_native_radial_window_regular_pair (L i)).2.2.1
  have ha0 (i : Ten) : x i 0 ∈ (A i)⁰ :=
    (actual_original_native_radial_window_regular_pair (L i)).2.2.2.1
  have hb0 (i : Ten) : x i 1 ∈ (A i)⁰ :=
    (actual_original_native_radial_window_regular_pair (L i)).2.2.2.2.1
  have hbar (i : Ten) : Ideal.Quotient.mk (Ideal.span ({x i 0} : Set (A i))) (x i 1) ∈
      ((A i) ⧸ Ideal.span ({x i 0} : Set (A i)))⁰ :=
    (actual_original_native_radial_window_regular_pair (L i)).2.2.2.2.2
  have hHW : H.comap (plain W) = ⊤ := actual_original_first_weight_off W m d
  have hKW : K₀.comap (outside W).ι = ⊤ := actual_original_first_base_weight_off W m d
  have hH (i : Ten) : H.comap (l i) = firstNativeExceptionalIdealSheaf (J i) ^ m i :=
    actual_original_first_weight_on_entire_native_Rees_window W m d (L i)
  have hK (i : Ten) : K₀.comap (u i) =
      ofIdealTop (((J i) ^ m i).map (Scheme.ΓSpecIso (A i)).inv.hom) :=
    actual_original_first_base_weight_window_ring_ideal W m (L i)
  exact actual_native_selected_weighted_ideal_direct_image p H K₀ (outside W) (plain W) hOff
    hHW hKW A J x hx hxJ hJ ha0 hb0 hbar u l HC hCov m hH hK

end
end EPI.Incidence.Coble.FirstNormalNativeWeight
