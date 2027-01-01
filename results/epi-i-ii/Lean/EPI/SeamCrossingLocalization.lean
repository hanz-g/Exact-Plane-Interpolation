import EPI.SeamCrossingMinor

/-! A principal neighbourhood on which the intersection scheme is exactly the rational point. -/
namespace EPI.Incidence.Coble.Crossing
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.Saturation
open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.JacobianOpen
open EPI.Incidence.Coble.PlaneOverlap
open EPI.Incidence.Coble.MarkedMeet
variable {K : Type u} [Field K] {v : Ten → K × K} {a b : Div}
variable {f g : Bin K} {z : Fin 2 → K}
theorem away (h : Single v a b f g z) :
    ∃ u : Bin K, eval z u ≠ 0 ∧
      (sumIdeal f g).map (algebraMap _ (Localization.Away u)) =
      (generators z).map (algebraMap _ (Localization.Away u)) := by
  obtain ⟨u,l,m⟩ := inverse_rows h
  refine ⟨u,l,le_antisymm (Ideal.map_mono ?_) (Ideal.map_le_iff_le_comap.mpr ?_)⟩
  · rw [← generators_eq]
    exact sup_le (Ideal.span_le.mpr ∘ Set.singleton_subset_iff.mpr <| (RingHom.mem_ker.mpr h.cross.2.1))
      (Ideal.span_le.mpr ∘ Set.singleton_subset_iff.mpr <| (RingHom.mem_ker.mpr h.cross.2.2.1))
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let φ := algebraMap (Bin K) (Localization.Away u)
  change φ (ProjectiveMarks.delta z i) ∈ (sumIdeal f g).map φ
  rw [← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.Away.algebraMap_isUnit u
    (S:=Localization.Away u)),← map_mul]
  exact Ideal.mem_map_of_mem _ (m i)

theorem sheaf_sup {R : Type u} [CommRing R] (I J : Ideal R) :
    sheaf (I ⊔ J) = sheaf I ⊔ sheaf J := by
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [BlowCenter.sheaf,Ideal.map_sup,ideal_sup,Pi.sup_apply,ofIdealTop_ideal]

end
end EPI.Incidence.Coble.Crossing
