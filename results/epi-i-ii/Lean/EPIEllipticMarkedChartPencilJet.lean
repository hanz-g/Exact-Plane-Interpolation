import EPIEllipticMarkedChartRemoveFactor

/-! Cancel a common section of degree one in two matched hyperplanes. This gives a comparison of pencils at length eleven from a comparison at length twelve. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}
variable {C D : Submodule S (PowerSeries S)}
variable {K : Type*} [Field K] [Algebra K S] {r : ℕ}
    {W : Type*} [AddCommGroup W] [Module K W] {φ : PowerSeries S →ₐ[S] PowerSeries S}
    {R T Z : Submodule K (PowerSeries K)}
open TateLine

theorem pencil_jet (f : W →ₗ[K] PowerSeries K)
    (l : d ≤ 1) (g : AtOrder d a) (h : AtOrder d b)
    (w : ∀ x, ∃ y ∈ V, project S 12 (a * φ (PowerSeries.map (algebraMap K S) (f x))) =
      project S 12 (b*y)) :
    ∃ t : (PowerSeries S)ˣ, ProductTest.window S 11 φ t.val (LinearMap.range f) ≤
      V.map (project S 11).toLinearMap := by
  obtain ⟨t,k⟩ := g.ratio h
  refine ⟨t,(window_le_iff ..).mpr fun x => ?_⟩
  obtain ⟨y,p,q⟩ := w x
  rw [k,mul_assoc] at q
  exact ⟨y,p,(divide_jet (h.divides l) q).symm⟩

theorem truncate_twelve (h : project S 12 a = project S 12 b) :
    project S 11 a = project S 11 b := by
  rw [← sub_eq_zero,← map_sub,project_zero]
  exact (pow_dvd_pow X (by decide : 11 ≤ 12)).trans
    ((project_zero _).mp (by rw [map_sub,h,sub_self]))

end
end EPI.Elliptic.MarkedChart
