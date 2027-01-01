import EPI.SeamExceptionalWeightLocal

/-! Weighted exceptional ideals with their complete local formulas and additive identities. -/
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
def weight (W : Ten → Fin 2 → R) (m : Ten → ℕ) : (Surface W).IdealSheafData :=
  ∏ j, point W j ^ m j

theorem cartier (d : Separated W) (m : Ten → ℕ) : (weight W m).IsEffectiveCartier :=
  TauCeti.isEffectiveCartier_prod (fun j _ =>
    TauCeti.isEffectiveCartier_pow (one_component d j).isEffectiveCartier (m j))

theorem away (d : Separated W) (m : Ten → ℕ) : (weight W m).comap (plain W) = 1 := by
  rw [weight,comap_prod]
  exact Finset.prod_eq_one (fun j _ => by rw [comap_pow,off d,one_pow])

theorem radial_weight (d : Separated W) (m : Ten → ℕ)
    (L : ProjectiveMarks.Window W j) (i : Fin 2) :
    (weight W m).comap (entry d L i) =
      ((BlowCenter.exceptional W).comap (entry d L i)) ^ m j := by
  rw [weight,comap_prod,Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [comap_pow,same]
  intro l _ t
  rw [comap_pow,other d L i t,one_pow]

theorem sum (W : Ten → Fin 2 → R) (m p : Ten → ℕ) :
    weight W (m+p) = weight W m * weight W p := by
  simp only [weight,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

theorem scale (W : Ten → Fin 2 → R) (m : Ten → ℕ) (n : ℕ) :
    weight W (fun j => m j * n) = weight W m ^ n := by
  simp only [weight,pow_mul,Finset.prod_pow]

end
end EPI.Incidence.Coble.ExceptionalWeight
