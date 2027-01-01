import BiranIIProjField

/-! Simultaneous power test on just the nonzero indices. Zero sections
play no role in distinguishing affine charts of Proj. -/
namespace BiranII
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

def projTwist (n : ℕ) (t : projIndex I) : Ideal (projChart I t) :=
  I.map (algebraMap A (projChart I t)) ^ n

theorem projTwist_of_mem {n : ℕ} {a : A} (ha : a ∈ I ^ n) (t : projIndex I) :
    a ∈ Ideal.comap (algebraMap A (projChart I t)) (projTwist I n t) := by
  change (algebraMap A (projChart I t)) a ∈ projTwist I n t
  rw [projTwist, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ ha

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] [Algebra K A]
    [IsDomain A] [Algebra.FiniteType K A]
    [Algebra.IsStandardSmoothOfRelativeDimension 2 K A]

theorem projTwist_criterion (p : A →ₐ[K] K) (n : ℕ) (a : A) :
    (∀ t : projIndex (atPoint p),
      a ∈ Ideal.comap (algebraMap A (projChart (atPoint p) t)) (projTwist (atPoint p) n t)) ↔
    a ∈ atPoint p ^ n := by
  refine ⟨fun h => ?_, fun ha => projTwist_of_mem _ ha⟩
  apply (localized_power_criterion (FractionRing A) p n a).mp
  intro f hi hf
  let t : projIndex (atPoint p) := ⟨f, hi, hf⟩
  let C := localizedChart (Localization.Away f) (FractionRing A) hf (atPoint p)
  let e : projChart (atPoint p) t ≃ₐ[A] C :=
    (projFieldEquiv (atPoint p) (FractionRing A) t).trans
      (localizedChartEquiv (Localization.Away f) (FractionRing A) hf (atPoint p) hi).symm
  have ha : a ∈ Ideal.comap (algebraMap A (projChart (atPoint p) t))
      ((atPoint p).map (algebraMap A (projChart (atPoint p) t)) ^ n) := h t
  rw [contract_chart_power (atPoint p) n e] at ha
  change algebraMap A C a ∈ ((atPoint p) ^ n).map (algebraMap A C)
  rw [Ideal.map_pow]
  exact ha

end
end BiranII
