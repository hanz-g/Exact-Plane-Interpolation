import EPIPaperITwoCoordinates

/-! The residue map of a localization at a rational maximal ideal. -/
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

abbrev origin (K : Type u) [Field K] : Ideal (Aff K) :=
  RingHom.ker (eval (0 : Fin 1 → K))

instance origin_prime (K : Type u) [Field K] : (origin K).IsPrime :=
  ((eval (0 : Fin 1 → K)).ker_isMaximal_of_surjective fun a => ⟨C a,eval_C a⟩).isPrime

abbrev Disk (K : Type u) [Field K] := Localization.AtPrime (origin K)

def residue0 (K : Type u) [Field K] : Disk K →+* K :=
  IsLocalization.lift (M:=(origin K).primeCompl) (g:=eval (0 : Fin 1 → K))
    (fun y => isUnit_iff_ne_zero.mpr (fun h => y.2 (RingHom.mem_ker.mpr h)))

@[simp] theorem residue0_map (p : Aff K) :
    residue0 K (algebraMap (Aff K) (Disk K) p) = eval (0 : Fin 1 → K) p :=
  IsLocalization.lift_eq (M:=(origin K).primeCompl) (g:=eval (0 : Fin 1 → K)) _ _

theorem residue0_surjective (K : Type u) [Field K] : Function.Surjective (residue0 K) :=
  fun a => ⟨algebraMap (Aff K) (Disk K) (C a), (residue0_map _).trans (eval_C _)⟩

theorem compare_residues [IsLocalRing R] (p q : R →+* K) (hp : Function.Surjective p)
    (hq : Function.Surjective q) : ∃ σ : K ≃+* K, ∀ z, σ (p z) = q z := by
  have h : p.ker ≤ q.ker := by rw [IsLocalRing.ker_eq_maximalIdeal p hp,
    IsLocalRing.ker_eq_maximalIdeal q hq]
  let f := p.liftOfSurjective hp ⟨q,h⟩
  have e : f.comp p = q := RingHom.liftOfSurjective_comp _ _ _
  have s : Function.Surjective f := by
    intro x
    obtain ⟨y,rfl⟩ := hq x
    exact ⟨p y,DFunLike.congr_fun e y⟩
  exact ⟨RingEquiv.ofBijective f ⟨f.injective,s⟩,DFunLike.congr_fun e⟩

end
end EPI.Incidence.Coble.TwoBranches
