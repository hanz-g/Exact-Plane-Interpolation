import EPI.SeamExceptionalWeightEquation
import BiranIIOriginalFirstNativeExceptionalIdealSheaf
import EPI.SeamBlowBaseEnds

/-! The actual ideal product of the old marked points on the original
native plane, its pullback to the old blowup, and its exact entire
Rees-window and unchanged-complement restrictions. All weights and
all ten original labels are retained. -/
namespace EPI.Incidence.Coble.FirstNormalNativeWeight
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.Copies
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] (W : Ten → Fin 2 → R) (m : Ten → ℕ)

def originalFirstBaseWeight : (Plane R).IdealSheafData :=
  ∏ j, (markedPoint (W j)).ker ^ m j

theorem actual_original_first_base_weight_comap_down :
    (originalFirstBaseWeight W m).comap (down W) = ExceptionalWeight.weight W m := by
  rw [originalFirstBaseWeight,ExceptionalWeight.weight,comap_prod]
  exact Finset.prod_congr rfl (fun j _ =>
    comap_pow (markedPoint (W j)).ker (down W) (m j))

private theorem mark_on_window_same {j : Ten} (L : ProjectiveMarks.Window W j) :
    (markedPoint (W j)).ker.comap (around L) = sheaf (radialIdeal L) := by
  have : IsClosedImmersion (atMark (W j) ≫ front R) := closed_point _
  rw [around,comap_comp,markedPoint,pull_kernel,point_formula,basic,pull_spec,radialIdeal]

private theorem mark_on_window_other {j k : Ten} (L : ProjectiveMarks.Window W j) (h : k ≠ j) :
    (markedPoint (W k)).ker.comap (around L) = 1 := by
  rw [one_eq_top,comap_eq_top_iff]
  apply top_unique
  intro x _
  change around L x ∉ ((markedPoint (W k)).ker.support : Set (Plane R))
  rw [Scheme.Hom.support_ker,(markedPoint (W k)).isClosedEmbedding.isClosed_range.closure_eq]
  rintro ⟨y,hy⟩
  exact h ((hits_iff L y).mp ⟨x,hy.symm⟩)

theorem actual_original_first_base_weight_on_window {j : Ten} (L : ProjectiveMarks.Window W j) :
    (originalFirstBaseWeight W m).comap (around L) = (sheaf (radialIdeal L)) ^ m j := by
  rw [originalFirstBaseWeight,comap_prod,Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [comap_pow,mark_on_window_same W L]
  intro k _ hk
  rw [comap_pow,mark_on_window_other W L hk,one_pow]

theorem actual_original_first_base_weight_window_ring_ideal {j : Ten} (L : ProjectiveMarks.Window W j) :
    (originalFirstBaseWeight W m).comap (around L) =
      ofIdealTop (((radialIdeal L) ^ m j).map
        (Scheme.ΓSpecIso (CommRingCat.of (LocalRing L))).inv.hom) := by
  rw [actual_original_first_base_weight_on_window W m L,BlowCenter.sheaf,Ideal.map_pow,ofIdealTop_pow]

private theorem mark_on_off (d : Separated W) (j : Ten) :
    (markedPoint (W j)).ker.comap (outside W).ι = 1 := by
  rw [one_eq_top,comap_eq_top_iff]
  apply top_unique
  intro x _
  change (outside W).ι x ∉ ((markedPoint (W j)).ker.support : Set (Plane R))
  rw [Scheme.Hom.support_ker,(markedPoint (W j)).isClosedEmbedding.isClosed_range.closure_eq]
  rintro ⟨y,hy⟩
  have hx : (outside W).ι x ∈ ((centre W).support : Set (Plane R)) := by
    rw [ProjectiveMarks.support d,Set.mem_iUnion]
    exact ⟨j,y,hy⟩
  exact x.2 hx

theorem actual_original_first_base_weight_off (d : Separated W) :
    (originalFirstBaseWeight W m).comap (outside W).ι = ⊤ := by
  rw [← one_eq_top,originalFirstBaseWeight,comap_prod]
  exact Finset.prod_eq_one (fun j _ => by rw [comap_pow,mark_on_off W d j,one_pow])

private theorem radial_exceptional_is_native {j : Ten} (L : ProjectiveMarks.Window W j) :
    (sheaf (radialIdeal L)).comap (contract (radialIdeal L)) =
      firstNativeExceptionalIdealSheaf (radialIdeal L) := by
  simp only [firstNativeExceptionalIdealSheaf,Scheme.Hom.ker_Spec_map,CommRingCat.hom_ofHom,Ideal.mk_ker,BlowCenter.sheaf]

theorem actual_original_first_weight_on_entire_native_Rees_window
    (d : Separated W) {j : Ten} (L : ProjectiveMarks.Window W j) :
    (ExceptionalWeight.weight W m).comap (upstairs d L) =
      firstNativeExceptionalIdealSheaf (radialIdeal L) ^ m j := by
  rw [← actual_original_first_base_weight_comap_down W m,← comap_comp,
    upstairs_down,comap_comp,actual_original_first_base_weight_on_window W m L,
    comap_pow,radial_exceptional_is_native W L]

theorem actual_original_first_weight_off (d : Separated W) :
    (ExceptionalWeight.weight W m).comap (plain W) = ⊤ :=
  (ExceptionalWeight.away d m).trans one_eq_top

end
end EPI.Incidence.Coble.FirstNormalNativeWeight
