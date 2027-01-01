import EPIOneMarkedReesPrincipalBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-! Actual principal sections on the same one-mark Rees scheme, using the qcqs
lemma for its proven two-affine cover. No new local model is substituted. -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace EPIOneMarkedRees.IdealSections.Principal
noncomputable section
variable {K : Type*} [Field K]

theorem rees_compact (p : K × K) : CompactSpace (ReesScheme p) := by
  have h : (⋃ i : Fin 2, (chartOpen p i : Set (ReesScheme p))) = Set.univ := by
    rw [← TopologicalSpace.Opens.coe_iSup, actual_two_chart_cover p]
    rfl
  exact ⟨h ▸ isCompact_iUnion (fun i : Fin 2 => (chartOpen_isAffine p i).isCompact)⟩

theorem rees_quasiSeparated (p : K × K) : QuasiSeparatedSpace (ReesScheme p) := by
  refine (ReesScheme p).quasiSeparatedSpace_of_isOpenCover (chartOpen p)
    (actual_two_chart_cover p) (chartOpen_isAffine p) ?_
  intro i j
  fin_cases i <;> fin_cases j
  · change IsCompact (((chartOpen p 0 ⊓ chartOpen p 0 : (ReesScheme p).Opens)) : Set (ReesScheme p))
    rw [inf_idem]
    exact (chartOpen_isAffine p 0).isCompact
  · change IsCompact (((chartOpen p 0 ⊓ chartOpen p 1 : (ReesScheme p).Opens)) : Set (ReesScheme p))
    rw [← overlapOpen_eq_inf]
    exact (overlapOpen_isAffine p).isCompact
  · change IsCompact (((chartOpen p 1 ⊓ chartOpen p 0 : (ReesScheme p).Opens)) : Set (ReesScheme p))
    rw [inf_comm, ← overlapOpen_eq_inf]
    exact (overlapOpen_isAffine p).isCompact
  · change IsCompact (((chartOpen p 1 ⊓ chartOpen p 1 : (ReesScheme p).Opens)) : Set (ReesScheme p))
    rw [inf_idem]
    exact (chartOpen_isAffine p 1).isCompact

private theorem zero_weight_all_sections (p : K × K) (s : Γ(ReesScheme p, ⊤)) :
    s ∈ (weightedIdealSheaf p 0).sections ⊤ := by
  refine (weightedIdealSheaf p 0).mem_sections_of_forall_exists fun z _ => ?_
  have hz : z ∈ ⨆ i, chartOpen p i := by
    rw [actual_two_chart_cover p]
    exact Set.mem_univ z
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
  refine ⟨chartOpen p i, homOfLE le_top, hi, ?_⟩
  rw [weightedChart_sections_eq, pow_zero, Ideal.one_eq_top, Ideal.map_top, Ideal.map_top]
  exact Submodule.mem_top

theorem topCoeff_bijective (p : K × K) : Function.Bijective (topCoeff p) := by
  constructor
  · intro f g h
    obtain ⟨t, _, huniq⟩ := (actual_topIdeal_unique_base p 0 (topCoeff p f)).mp
      (zero_weight_all_sections p (topCoeff p f))
    have hF : f = t := huniq f ⟨by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, rfl⟩
    have hG : g = t := huniq g ⟨by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, h.symm⟩
    exact hF.trans hG.symm
  · intro s
    obtain ⟨t, ht, _⟩ := (actual_topIdeal_unique_base p 0 s).mp (zero_weight_all_sections p s)
    exact ⟨t, ht.2⟩

abbrev gammaPrincipal (p : K × K) (d : R K) : (ReesScheme p).Opens :=
  (ReesScheme p).basicOpen (topCoeff p d)

theorem gammaPrincipal_eq_preimage (p : K × K) (d : R K) :
    gammaPrincipal p d = principalPreimage p d :=
  (principalPreimage_eq_basicOpen p d).symm

abbrev GammaAway (p : K × K) (d : R K) := Γ(ReesScheme p, gammaPrincipal p d)

/-- Exactly the algebra of the actual structure-sheaf restriction to this basic open. -/
local instance gammaAwayAlgebra (p : K × K) (d : R K) :
    Algebra Γ(ReesScheme p, ⊤) (GammaAway p d) :=
  Scheme.algebra_section_section_basicOpen (topCoeff p d)

theorem gammaAway_isLocalization (p : K × K) (d : R K) :
    IsLocalization.Away (topCoeff p d) (GammaAway p d) := by
  let := rees_compact p
  let := rees_quasiSeparated p
  exact isLocalization_basicOpen_of_qcqs (U := ⊤) CompactSpace.isCompact_univ
    isQuasiSeparated_univ (topCoeff p d)

/-- The canonical localized coefficient hom, into sections on the actual principal open of Y. -/
def localizedCoeff (p : K × K) (d : R K) : Localization.Away d →+* GammaAway p d := by
  letI := gammaAway_isLocalization p d
  exact IsLocalization.Away.map (Localization.Away d) (GammaAway p d) (topCoeff p) d

theorem localizedCoeff_on_base (p : K × K) (d t : R K) :
    localizedCoeff p d (algebraMap (R K) (Localization.Away d) t) =
      algebraMap Γ(ReesScheme p, ⊤) (GammaAway p d) (topCoeff p t) := by
  let := gammaAway_isLocalization p d
  unfold localizedCoeff IsLocalization.Away.map
  exact IsLocalization.map_eq _ t

theorem localizedCoeff_bijective (p : K × K) (d : R K) :
    Function.Bijective (localizedCoeff p d) := by
  let := gammaAway_isLocalization p d
  constructor
  · apply (IsLocalization.Away.map_injective_iff (S := Localization.Away d)
      (Q := GammaAway p d) (topCoeff p) d).mpr
    intro t ht
    have hz : t = 0 := (topCoeff_bijective p).1 (ht.trans (map_zero (topCoeff p)).symm)
    exact ⟨0, by rw [hz, mul_zero]⟩
  · apply (IsLocalization.Away.map_surjective_iff (Localization.Away d)
      (GammaAway p d) (topCoeff p) d).mpr
    intro t
    obtain ⟨a, ha⟩ := (topCoeff_bijective p).2 t
    exact ⟨a, 0, by simpa only [pow_zero, one_mul] using ha⟩

end
end EPIOneMarkedRees.IdealSections.Principal
