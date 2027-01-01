import EPI.IntegralWitness
import BiranIICommonPlane

/-!
A characteristic-free certificate for generic exactness in characteristic zero.
A single integral tuple witnesses a **finite** family after every sufficiently
large prime reduction. Countably many conditions in characteristic zero use
the original uncountable-field theorem, with its separate hypotheses.
-/
namespace EPIShared.ActualAtSitesMatrix
open BiranII LinearMap Module
noncomputable section
set_option autoImplicit false
universe u
variable {ι K : Type*} [Field K] [Fintype ι]

/-- The maximal minors have the smaller of the two actual dimensions as size. -/
def FullMinor (n : ι → ℕ) (d : ℕ) : Prop :=
  HasMinor n d (min (tri d) (jetLength n))

theorem fullMinor_of_exact {n : ι → ℕ} {d : ℕ} {p : ι → K × K}
    (hp : planeExact n p d) : FullMinor n d := by
  rw [planeExact_iff_rank, rank_specialize] at hp
  exact hasMinor_of_rank p hp

theorem common_exact_integers {α : Type*} [Fintype α] (n : α → ι → ℕ) (d : α → ℕ)
    (h : ∀ a, FullMinor (n a) (d a)) :
    ∃ (z : ι → ℤ × ℤ) (N : ℤ), N ≠ 0 ∧
      ∀ (L : Type u) [Field L], (N : L) ≠ 0 →
        Function.Injective (atIntegers L z) ∧ ∀ a, planeExact (n a) (atIntegers L z) (d a) := by
  obtain ⟨z,N,hN,hh⟩ := common_integer_witness.{u} n d
    (fun a => min (tri (d a)) (jetLength (n a))) h
  refine ⟨z,N,hN,fun L _ hn => ⟨(hh L hn).1,fun a => ?_⟩⟩
  rw [planeExact_iff_rank, rank_specialize]
  exact (hh L hn).2 a

theorem prime_good_of_gt {N : ℤ} (hN : N ≠ 0) {q : ℕ} (hq : N.natAbs < q) :
    (N : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact fun hd => hq.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hd)

/-- The same labels and the same coordinates work simultaneously. -/
theorem common_large_prime {α : Type*} [Fintype α] (n : α → ι → ℕ) (d : α → ℕ)
    (h : ∀ a, FullMinor (n a) (d a)) :
    ∃ (z : ι → ℤ × ℤ) (B : ℕ), ∀ (q : ℕ) [Fact q.Prime], B < q →
      Function.Injective (atIntegers (ZMod q) z) ∧
      ∀ a, planeExact (n a) (atIntegers (ZMod q) z) (d a) := by
  obtain ⟨z,N,hN,hh⟩ := common_exact_integers.{0} n d h
  exact ⟨z, N.natAbs, fun q _ hq => hh (ZMod q) (prime_good_of_gt hN hq)⟩

/-- Existence of a modular certificate. The prime and tuple may depend on
this one test, including its degree. -/
def PrimeTest (n : ι → ℕ) (d : ℕ) : Prop :=
  ∃ (q : ℕ) (_hq : Fact q.Prime) (p : ι → ZMod q × ZMod q),
    Function.Injective p ∧ planeExact n p d

theorem primeTest_iff_fullMinor (n : ι → ℕ) (d : ℕ) :
    PrimeTest n d ↔ FullMinor n d := by
  constructor
  · rintro ⟨q,hq,p,_,hp⟩
    exact fullMinor_of_exact hp
  · intro h
    obtain ⟨z,B,hz⟩ := common_large_prime (fun _ : Unit => n) (fun _ => d) (fun _ => h)
    obtain ⟨q,hle,hq⟩ := Nat.exists_infinite_primes (B+1)
    let _ : Fact q.Prime := ⟨hq⟩
    exact ⟨q, inferInstance, _, (hz q hle).1, (hz q hle).2 ()⟩

variable [CharZero K]

theorem genericExact_iff_fullMinor (n : ι → ℕ) (d : ℕ) :
    genericExact K n d ↔ FullMinor n d := by
  constructor
  · intro h
    obtain ⟨p,_,hp⟩ := generic_witness h
    exact fullMinor_of_exact hp
  · intro h
    obtain ⟨z,N,hN,hz⟩ := common_exact_integers (fun _ : Unit => n) (fun _ => d)
      (fun _ => h)
    exact generic_of_one n (atIntegers K z) d ((hz K (Int.cast_ne_zero.mpr hN)).2 ())

theorem genericExact_iff_primeTest (n : ι → ℕ) (d : ℕ) :
    genericExact K n d ↔ PrimeTest n d :=
  (genericExact_iff_fullMinor n d).trans (primeTest_iff_fullMinor n d).symm

/-- The witness can live over an unrelated field, without an embedding into K. -/
theorem genericExact_of_exact_over {L : Type*} [Field L] {n : ι → ℕ} {d : ℕ}
    {p : ι → L × L} (h : planeExact n p d) : genericExact K n d :=
  (genericExact_iff_fullMinor n d).mpr (fullMinor_of_exact h)

/-- One very general tuple for every multiplicity vector and degree admitting
a modular certificate. The converse is also true at this tuple. -/
theorem common_marking_iff_primeTest [Uncountable K] :
    ∃ p : ι → K × K, Function.Injective p ∧
      ∀ (n : ι → ℕ) (d : ℕ), planeExact n p d ↔ PrimeTest n d := by
  obtain ⟨p,hp,ht⟩ := all_generic (ι := ι) (K := K)
  refine ⟨p,hp,fun n d => ?_⟩
  rw [← genericExact_iff_primeTest (K := K)]
  exact ⟨generic_of_one n p d, ht n d⟩

end
end EPIShared.ActualAtSitesMatrix
