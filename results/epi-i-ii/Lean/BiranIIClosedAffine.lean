import BiranIIMarkAffine
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Rational marks and closed primes, over the original algebraically closed field.
A reduced affine chart has enough marks even when the field is countable. -/
namespace BiranII
universe u
noncomputable section
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

def affine_mark (p : A →ₐ[K] K) : PrimeSpectrum A :=
  ⟨atPoint p, (mark_ideal_maximal p).isPrime⟩

theorem affine_mark_injective :
    Function.Injective (affine_mark (K := K) (A := A)) := by
  intro p q h
  exact mark_ideal_injective (K := K) (congrArg PrimeSpectrum.asIdeal h)

theorem affine_mark_closed (p : A →ₐ[K] K) :
    IsClosed ({affine_mark p} : Set (PrimeSpectrum A)) :=
  (affine_mark p).isClosed_singleton_iff_isMaximal.mpr (mark_ideal_maximal p)

variable [IsAlgClosed K] [Algebra.FiniteType K A]

variable (K) in
theorem affine_mark_unique (x : PrimeSpectrum A) (hx : IsClosed ({x} : Set (PrimeSpectrum A))) :
    ∃! p : A →ₐ[K] K, affine_mark p = x := by
  let _ : x.asIdeal.IsMaximal := x.isClosed_singleton_iff_isMaximal.mp hx
  obtain ⟨p,hp⟩ := ex_maximal (K := K) x.asIdeal
  have h : affine_mark p = x := PrimeSpectrum.ext hp
  exact ⟨p,h,fun q hq => affine_mark_injective (hq.trans h.symm)⟩

theorem mark_separates [IsReduced A] (a : A) (h : ∀ p : A →ₐ[K] K, p a = 0) : a = 0 := by
  have hJ : (⊥ : Ideal A).jacobson = ⊥ :=
    (isJacobsonRing_of_finiteType (A := K) (B := A)).out Ideal.isRadical_bot
  have ha : a ∈ (⊥ : Ideal A).jacobson := by
    apply Ideal.mem_sInf.mpr
    intro I hI
    let _ : I.IsMaximal := hI.2
    obtain ⟨p,hp⟩ := ex_maximal (K := K) I
    rw [← hp, mem_atPoint]
    exact h p
  rwa [hJ, Ideal.mem_bot] at ha

end
end BiranII
