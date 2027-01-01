import EPI.SeamRadialChartModel
import EPI.SeamBlowBaseEnds
import BiranIISelectedNativeVerticalIntegralCover
import BiranIINativeStandardProjectivePlaneIntegral

/-! The actual *entire* old native blowup is integral by its own
unchanged open and actual Rees windows. The old generic affine
point witnesses that the complement of the real marked centre is
nonempty. No new surface or another set of marks is introduced. -/
namespace EPI.Incidence.Coble.FirstNormalNativeWeight
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.Copies
open BiranII.SelectedNativeVerticalIntegralCover
open BiranII.NativeStandardProjectivePlaneIntegral
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K] (W : Ten → Fin 2 → K)

theorem actual_original_native_first_off_cartesian :
    IsPullback (𝟙 (outside W).toScheme) (plain W) (outside W).ι (down W) :=
  IsOpenImmersion.isPullback (𝟙 (outside W).toScheme) (plain W) (outside W).ι (down W)
    ((plain_down W).trans (Category.id_comp _).symm)
    (by rw [Scheme.Opens.opensRange_ι,plain_range])

theorem actual_original_native_first_off_nonempty (d : Separated W) :
    Nonempty ↥(outside W).toScheme := by
  let η : SpecOf (Polys K) := ⟨⊥,Ideal.isPrime_bot⟩
  have h : front K η ∈ outside W := by
    intro hz
    change front K η ∈ ((centre W).support : Set (Plane K)) at hz
    rw [ProjectiveMarks.support d,Set.mem_iUnion] at hz
    obtain ⟨j,y,hy⟩ := hz
    have hy' : front K (atMark (W j) y) = front K η := hy
    have hη : atMark (W j) y = η := (front K).isOpenEmbedding.injective hy'
    have hδ : delta (W j) 0 ∈ (atMark (W j) y).asIdeal := by
      change MvPolynomial.eval (W j) (delta (W j) 0) ∈ y.asIdeal
      rw [evaluate,sub_self]
      exact y.asIdeal.zero_mem
    rw [hη] at hδ
    have ht := RadialChart.center_X (W j) (0 : Fin 2)
    have he : (RadialChart.shift (W j)).symm (X 0) = delta (W j) 0 := ht
    have hδ0 : delta (W j) 0 = 0 := Ideal.mem_bot.mp hδ
    have h0 : (RadialChart.shift (W j)).symm (X 0) = 0 := he.trans hδ0
    exact MvPolynomial.X_ne_zero (R := K) (0 : Fin 2)
      ((RadialChart.shift (W j)).symm.injective
        (h0.trans (map_zero (RadialChart.shift (W j)).symm).symm))
  exact ⟨⟨front K η,h⟩⟩

theorem actual_original_native_first_all_window_cover
    (d : Separated W) (L : Neighborhoods W) :
    (outside W) ⊔ (⨆ i : Ten, (around (L i)).opensRange) = ⊤ := by
  apply top_unique
  intro z _
  rcases cover_plane d L z with hz|⟨i,hi⟩
  · exact (show outside W ≤ outside W ⊔ (⨆ i : Ten, (around (L i)).opensRange)
      from le_sup_left) hz
  · exact (show (⨆ i : Ten, (around (L i)).opensRange) ≤
      outside W ⊔ (⨆ i : Ten, (around (L i)).opensRange) from le_sup_right)
      ((le_iSup (fun k : Ten => (around (L k)).opensRange) i)
        (Scheme.Hom.mem_opensRange.mpr hi))

theorem actual_original_native_first_integral (d : Separated W) :
    IsIntegral (Surface W) := by
  let _ : IsIntegral (Plane K) :=
    actual_native_coordinate_projective_space_integral (k := K) (0 : Fin 3)
  let L := chooseAll d
  let A (i : Ten) := CommRingCat.of (LocalRing (L i))
  let J (i : Ten) : Ideal (A i) := radialIdeal (L i)
  let U (i : Ten) := (around (L i)).opensRange
  let u (i : Ten) : Spec (A i) ⟶ Plane K := around (L i)
  let l (i : Ten) : Proj (reesAlgebra.grade (J i)) ⟶ Surface W := upstairs d (L i)
  exact actual_selected_vertical_is_integral_by_its_native_rees_cover
    (down W) (centre W) U (outside W) rfl
    (actual_original_native_first_off_nonempty W d)
    (actual_original_native_first_all_window_cover W d L)
    A J u (fun i => inferInstanceAs (IsOpenImmersion (around (L i))))
    (fun i => rfl) l (plain W)
    (fun i => upstairs_square d (L i)) (actual_original_native_first_off_cartesian W)
    (fun i => window_formula d (L i))

end
end EPI.Incidence.Coble.FirstNormalNativeWeight
