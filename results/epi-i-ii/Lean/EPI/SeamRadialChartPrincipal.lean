import EPI.SeamRadialChartEntry

/-! Scheme-theoretic pullback of the moving point ideal to the unlocalized polar chart. -/
namespace EPI.Incidence.Coble.RadialChart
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
open TauCeti.AlgebraicGeometry
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
theorem delta_radial (w : Fin 2 → R) (i k : Fin 2) :
    radial w i (delta w k) = X 0 * PlaneBlowup.ray i (X 1) k := by
  rw [delta,map_sub,radial_X,radial_C,add_sub_cancel_right]

theorem principal (w : Fin 2 → R) (i : Fin 2) :
    (generators w).map (radial w i) = Ideal.span {X 0} := by
  rw [generators,Ideal.map_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨a,⟨k,rfl⟩,rfl⟩
    rw [delta_radial]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  apply Ideal.span_le.mpr
  rintro _ h
  obtain rfl := Set.mem_singleton_iff.mp h
  exact Ideal.subset_span ⟨delta w i,Set.mem_range_self _,by
    rw [delta_radial,PlaneBlowup.ray_eq,mul_one]⟩

theorem single_pull (w : Fin 2 → R) (i : Fin 2) :
    ((atMark w).ker).comap (Spec.map (CommRingCat.ofHom (radial w i))) =
      sheaf (Ideal.span {X 0} : Ideal (Polys R)) := by
  rw [point_formula,pull_spec,principal]

end
end EPI.Incidence.Coble.RadialChart
