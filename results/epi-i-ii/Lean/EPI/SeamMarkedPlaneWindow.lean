import EPI.SeamMarkedPlaneGenerators

/-! A single separator clears all nine unwanted components, with exponent one, over any target ring. -/
namespace EPI.Incidence.Coble.ProjectiveMarks
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
structure Window (W : Ten → Fin 2 → R) (j : Ten) where
  mask : Polys R
  one : MvPolynomial.eval (W j) mask = 1
  zero : ∀ k, k ≠ j → MvPolynomial.eval (W k) mask = 0

theorem windows (d : Separated W) (j : Ten) : Nonempty (Window W j) := by
  obtain ⟨f,t⟩ := all_values d (Pi.single j 1)
  exact ⟨f,by simpa only [Pi.single_eq_same] using! congrFun t j,
    fun k h => by simpa only [Pi.single_eq_of_ne h] using! congrFun t k⟩

variable {j : Ten}

theorem subset_single (W : Ten → Fin 2 → R) (j : Ten) :
    RingHom.ker (readings W) ≤ pointIdeal (W j) :=
  fun _ h => RingHom.mem_ker.mpr (congrFun (RingHom.mem_ker.mp h) j)

theorem masked (L : Window W j) {f : Polys R} (h : f ∈ pointIdeal (W j)) :
    L.mask * f ∈ RingHom.ker (readings W) := by
  apply RingHom.mem_ker.mpr
  funext k
  change MvPolynomial.eval (W k) (L.mask * f) = 0
  rw [map_mul]
  by_cases t : k = j
  · rw [t,RingHom.mem_ker.mp h,mul_zero]
  rw [L.zero _ t,zero_mul]

theorem restrict_ideal (L : Window W j) (φ : Polys R →+* S) (h : IsUnit (φ L.mask)) :
    (RingHom.ker (readings W)).map φ = (generators (W j)).map φ := by
  rw [← generators_eq]
  apply le_antisymm (Ideal.map_mono (subset_single _ _))
  apply Ideal.map_le_iff_le_comap.mpr
  intro f t
  have w := Ideal.mem_map_of_mem φ (masked L t)
  rw [map_mul] at w
  exact (Ideal.unit_mul_mem_iff_mem _ h).mp w

end
end EPI.Incidence.Coble.ProjectiveMarks
