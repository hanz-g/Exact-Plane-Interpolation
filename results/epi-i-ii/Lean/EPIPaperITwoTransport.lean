import EPIPaperITwoResidueChange

/-! The translation and residue-field automorphism act on the actual localizations. -/
namespace EPI.Incidence.Coble.TwoBranches
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
open MvPolynomial
variable {R : Type u} [CommRing R]

variable {M : Ideal (Aff K)} [M.IsPrime]

theorem regular_map (a : Fin 1 → K) (h : M = RingHom.ker (eval a)) (σ : K ≃+* K) :
    Submonoid.map (coordinate a σ).toMonoidHom M.primeCompl = (origin K).primeCompl := by
  have aux (p : Aff K) : p ∈ M.primeCompl ↔ coordinate a σ p ∈ (origin K).primeCompl := by
    simp only [Ideal.mem_primeCompl_iff, h, origin, RingHom.mem_ker, coordinate_at_zero,
      map_eq_zero_iff _ σ.injective]
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (aux x).mp hx
  · intro hp
    obtain ⟨x,rfl⟩ := (coordinate a σ).surjective p
    exact ⟨x,(aux x).mpr hp,rfl⟩

def transport (a : Fin 1 → K) (h : M = RingHom.ker (eval a)) (σ : K ≃+* K) :
    Localization.AtPrime M ≃+* Disk K :=
  IsLocalization.ringEquivOfRingEquiv _ _ (coordinate a σ) (regular_map a h σ)

theorem transport_residue (a : Fin 1 → K) (h : M = RingHom.ker (eval a)) (σ : K ≃+* K)
    (p : Aff K) : residue0 K (transport a h σ (algebraMap _ _ p)) = σ (eval a p) := by
  rw [transport,IsLocalization.ringEquivOfRingEquiv_eq, residue0_map,coordinate_at_zero]

end
end EPI.Incidence.Coble.TwoBranches
