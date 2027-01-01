import EPIPaperISexticOriginalCobleDVRReesAwayCut
import BiranIISurjectiveKernelSquare

/-! The first Coble affine plane over the actual closed coefficient point,
on the same rings and base arrows as the original marked Rees cut. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open BiranII.SurjectiveKernelSquare
universe u
variable (K : Type u) [Field K]
local notation "R" => PowerSeries K
local notation "ρ" => (PowerSeries.constantCoeff : R →+* K)
local notation "B" => MvPolynomial (Fin 2) R
local notation "B₀" => MvPolynomial (Fin 2) K
local notation "c" => (MvPolynomial.C : R →+* B)
local notation "c₀" => (MvPolynomial.C : K →+* B₀)
local notation "r" => MvPolynomial.map (σ := Fin 2) ρ

private theorem originalCobleDVRBaseCut_kernel :
    RingHom.ker ρ = Ideal.span ({(PowerSeries.X : R)} : Set R) := by
  apply Ideal.ext
  intro a
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  exact PowerSeries.X_dvd_iff.symm

theorem originalCobleDVRAffinePlaneCut_cartesian :
    IsPullback (Spec.map (CommRingCat.ofHom r)) (Spec.map (CommRingCat.ofHom c₀))
      (Spec.map (CommRingCat.ofHom c)) (Spec.map (CommRingCat.ofHom ρ)) := by
  have h : (r).comp c = (c₀).comp ρ := RingHom.ext (MvPolynomial.map_C ρ)
  have hk : (RingHom.ker ρ).map c = RingHom.ker r := by
    calc
      _ = (Ideal.span ({(PowerSeries.X : R)} : Set R)).map c :=
        congrArg (fun I : Ideal R => I.map c) (originalCobleDVRBaseCut_kernel K)
      _ = Ideal.span ({c PowerSeries.X} : Set B) := by
        rw [Ideal.map_span, Set.image_singleton]
      _ = _ := (originalCobleDVRReesAffineCut_kernel K).symm
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (isPushout_of_surjective_ker_map c ρ r c₀ PowerSeries.constantCoeff_surj
      (MvPolynomial.map_surjective (σ := Fin 2) ρ PowerSeries.constantCoeff_surj) h hk)

end EPIPaperISexticProj.E0AlgebraicSpecialization
