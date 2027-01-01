import BiranIIProjReadEquiv
import BiranIIProjTwist

/-! A comparison at the level of ideals in the whole ring of regular
functions. The required twist test is evaluated on individual charts. -/
namespace BiranII
noncomputable section
universe u
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {I : Ideal A}

def projReadIdeal (r : ∀ t : projIndex I, R →ₐ[A] projChart I t) (n : ℕ) : Ideal R :=
  ⨅ t, (projTwist I n t).comap (r t).toRingHom

theorem mem_projReadIdeal (r : ∀ t : projIndex I, R →ₐ[A] projChart I t)
    (n : ℕ) (s : R) :
    s ∈ projReadIdeal r n ↔ ∀ t, r t s ∈ projTwist I n t := by
  unfold projReadIdeal
  exact Ideal.mem_iInf

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] [Algebra K A]
    [IsDomain A] [Algebra.FiniteType K A]
    [Algebra.IsStandardSmoothOfRelativeDimension 2 K A]
    (p : A →ₐ[K] K) (r : ∀ t : projIndex (atPoint p), R →ₐ[A] projChart (atPoint p) t)

theorem projRead_contract (n : ℕ) :
    (projReadIdeal r n).comap (algebraMap A R) = atPoint p ^ n := by
  ext a
  rw [Ideal.mem_comap, mem_projReadIdeal]
  simp only [AlgHom.commutes]
  exact projTwist_criterion p n a

theorem projRead_ideal_eq (hp : hasChartPair (atPoint p))
    (hr : ∃ t, Function.Injective (r t)) (n : ℕ) :
    projReadIdeal r n = (atPoint p ^ n).map (algebraMap A R) := by
  rw [← projRead_contract p r n]
  exact (Ideal.map_comap_of_surjective _ (projRead_bijective r hp hr).2 _).symm

end
end BiranII
