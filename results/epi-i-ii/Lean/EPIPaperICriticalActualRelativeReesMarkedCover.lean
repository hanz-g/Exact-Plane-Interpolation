import EPIPaperICriticalActualRelativeReesCutRange
import EPIPaperICriticalActualRelativeReesOffCenterArm
import EPIPaperICriticalActualRelativeSeparatorMarkUnit
import EPIPaperICriticalActualRelativeReesTwoChartsOverSeparator

/-! Actual marked two-chart opens and the actual off-centre arm cover the
single relative Rees scheme over the original marked DVR. -/
namespace EPIPaperI.CriticalActualRelativeReesMarkedCover
open AlgebraicGeometry TopologicalSpace
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesCutRange EPIPaperI.CriticalActualRelativeReesOffCenterArm
open EPIPaperI.CriticalActualRelativeSeparatorMarkUnit
open EPIPaperI.CriticalActualRelativeReesTwoChartsOverSeparator
open scoped AlgebraicGeometry BigOperators

noncomputable section
universe u
variable {k : Type u} [Field k]

def originalRelativeMarkedCover (p : Marks k) :
    (Fin 10 × Fin 2) ⊕ Unit → (Proj (reesAlgebra.grade (center p))).Opens
  | .inl (i, a) => (cutInclusion p i a).opensRange
  | .inr _ => (projection p) ⁻¹ᵁ relativeCenterComplement p

theorem original_relative_marked_cover (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    (⨆ b, originalRelativeMarkedCover p b) = ⊤ := by
  apply le_antisymm le_top
  intro x _
  let y : PrimeSpectrum (Plane k) := projection p x
  by_cases hc : center p ≤ y.asIdeal
  · have hprod : (∏ i : Fin 10, mark p i) ≤ y.asIdeal := (center_product p hp).symm ▸ hc
    obtain ⟨i, _, hi⟩ := y.isPrime.prod_le.mp hprod
    have hn : separator p i ∉ y.asIdeal :=
      original_separator_not_mem_prime_over_own_mark p hp i y.asIdeal hi
    have he : x ∈ (projection p) ⁻¹ᵁ PrimeSpectrum.basicOpen (separator p i) := hn
    have hs : x ∈ Proj.basicOpen (reesAlgebra.grade (center p))
        (algebraMap (Plane k) (reesAlgebra (center p)) (separator p i)) :=
      (original_projection_coeff_open p (separator p i)) ▸ he
    obtain ⟨a, ha⟩ := original_two_chart_points_over_separator p i x hs
    refine Opens.mem_iSup.mpr ⟨.inl (i, a), ?_⟩
    change x ∈ (cutInclusion p i a).opensRange
    rw [original_cut_opensRange]
    exact Opens.mem_inf.mpr ⟨ha, he⟩
  · exact Opens.mem_iSup.mpr ⟨.inr (),
      (relative_center_complement_membership p y).mpr hc⟩

end
end EPIPaperI.CriticalActualRelativeReesMarkedCover
