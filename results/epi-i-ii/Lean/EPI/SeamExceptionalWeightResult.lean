import EPI.SeamExceptionalWeightEquation

/-! Global total-transform factorization and its specialization, without requiring flatness of the change of base. -/
namespace EPI.Incidence.Coble.ExceptionalWeight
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
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
def Exact (W : Ten → Fin 2 → R) (m : Ten → ℕ) (F : Polys R) :=
  ∀ (j : Ten) (i : Fin 2), ∃ G : Polys R,
    radial (W j) i F = X 0 ^ m j * G ∧ Cancels (X 0) G

theorem total_factor [IsNoetherianRing R] {J : (Plane R).IdealSheafData} {F : Polys R}
    (d : Separated W) {m : Ten → ℕ} (f : J.comap (front R) = principal F) (a : Exact W m F) :
    J.comap (down W) = weight W m * StrictCurve.transform W J := by
  apply compare d
  · rw [← comap_comp,plain_down,comap_mul,away d,one_mul,StrictCurve.on_plain]
  intro j L i
  obtain ⟨G,p,t⟩ := a j i
  rw [← comap_comp,StrictCurve.total d L i f p,weighted_equation d L i m,comap_mul,
    StrictCurve.on_entry d L i f p t]

theorem unique (d : Separated W) (m : Ten → ℕ) {B C : (Surface W).IdealSheafData}
    (a : weight W m * B = weight W m * C) : B = C := (cartier d m).mul_left_cancel a

theorem specialize {U : Ten → Fin 2 → S} (σ : R →+* S) (t : Surface U ⟶ Surface W)
    (p : t ≫ down W = down U ≫ BlowBase.planeMap σ) (h : PlaneBase.change σ W = U)
    {m : Ten → ℕ} {J : (Plane R).IdealSheafData} {T : (Surface W).IdealSheafData}
    (e : J.comap (down W) = weight W m * T) :
    (J.comap (BlowBase.planeMap σ)).comap (down U) = weight U m * T.comap t := by
  rw [← comap_comp,← p,comap_comp,e,comap_mul,weight_change σ t p h]

end
end EPI.Incidence.Coble.ExceptionalWeight
