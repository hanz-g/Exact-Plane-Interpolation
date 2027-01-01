import EPIPaperISexticOriginalCobleDVRMarkedCenterPowers
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Coeff
import TauCeti.RingTheory.ReesAlgebra.Grading

/-! The actual coefficientwise central specialization of the original
marked DVR Rees algebra, keeping its original ordered center and grading.
The scheme-level scheme fibre comparison is a separate consumer. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIOneMarkedRees
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local notation "cobleJ" => fun v : Fin 10 → K × K => center (originalCobleDVRMarkedArc K v)
local notation "cobleJ₀" => OriginalCobleOldCoordinateCenter K
local notation "cobleRho" => MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))

def originalCobleDVRMarkedReesCut (v : Fin 10 → K × K) :
    reesAlgebra (cobleJ v) →+* reesAlgebra cobleJ₀ where
  toFun x := ⟨Polynomial.map cobleRho x.val, by
    apply (mem_reesAlgebra_iff cobleJ₀ _).mpr
    intro n
    rw [Polynomial.coeff_map, ← originalCobleDVRMarkedCenter_pow_specializes K v n]
    exact Ideal.mem_map_of_mem cobleRho ((mem_reesAlgebra_iff (cobleJ v) _).mp x.property n)⟩
  map_one' := Subtype.ext ((Polynomial.mapRingHom cobleRho).map_one)
  map_mul' x y := Subtype.ext ((Polynomial.mapRingHom cobleRho).map_mul x.val y.val)
  map_zero' := Subtype.ext ((Polynomial.mapRingHom cobleRho).map_zero)
  map_add' x y := Subtype.ext ((Polynomial.mapRingHom cobleRho).map_add x.val y.val)

theorem originalCobleDVRMarkedReesCut_on_coeff (v : Fin 10 → K × K)
    (x : reesAlgebra (cobleJ v)) (n : ℕ) :
    (originalCobleDVRMarkedReesCut K v x).val.coeff n = cobleRho (x.val.coeff n) :=
  Polynomial.coeff_map cobleRho n

theorem originalCobleDVRMarkedReesCut_surjective (v : Fin 10 → K × K) :
    Function.Surjective (originalCobleDVRMarkedReesCut K v) := by
  classical
  intro p
  have hrho : Function.Surjective cobleRho :=
    MvPolynomial.map_surjective (σ := Fin 2)
      (PowerSeries.constantCoeff : PowerSeries K →+* K) PowerSeries.constantCoeff_surj
  have hex (n : ℕ) : ∃ a ∈ (cobleJ v)^n, cobleRho a = p.val.coeff n := by
    have hp : p.val.coeff n ∈ cobleJ₀ ^ n := (mem_reesAlgebra_iff cobleJ₀ _).mp p.property n
    rw [← originalCobleDVRMarkedCenter_pow_specializes K v n] at hp
    exact (Ideal.mem_map_iff_of_surjective cobleRho hrho).mp hp
  choose a ha he using hex
  let liftMono (n : ℕ) : reesAlgebra (cobleJ v) :=
    ⟨Polynomial.monomial n (a n), reesAlgebra.monomial_mem.mpr (ha n)⟩
  have hm (n : ℕ) : originalCobleDVRMarkedReesCut K v (liftMono n) =
      (⟨Polynomial.monomial n (p.val.coeff n), reesAlgebra.monomial_coeff_mem p n⟩ :
        reesAlgebra cobleJ₀) := by
    apply Subtype.ext
    change Polynomial.map cobleRho (Polynomial.monomial n (a n)) = _
    have hmon : Polynomial.map cobleRho (Polynomial.monomial n (a n)) =
        Polynomial.monomial n (cobleRho (a n)) := Polynomial.map_monomial cobleRho
    exact hmon.trans (congrArg (Polynomial.monomial n) (he n))
  refine ⟨∑ n ∈ p.val.support, liftMono n, ?_⟩
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun n _ => hm n)).trans (reesAlgebra.as_sum_support p).symm

def originalCobleDVRMarkedReesGradedCut (v : Fin 10 → K × K) :
    reesAlgebra.grade (cobleJ v) →+*ᵍ reesAlgebra.grade cobleJ₀ :=
  { originalCobleDVRMarkedReesCut K v with
    map_mem := by
      intro n x hx
      obtain ⟨f, hf, he⟩ := reesAlgebra.mem_grade_iff.mp hx
      have hfp : cobleRho f ∈ cobleJ₀ ^ n := by
        rw [← originalCobleDVRMarkedCenter_pow_specializes K v n]
        exact Ideal.mem_map_of_mem cobleRho hf
      have he' : Polynomial.monomial n f = x.val := he
      apply reesAlgebra.mem_grade_iff.mpr
      refine ⟨cobleRho f, hfp, ?_⟩
      change Polynomial.monomial n (cobleRho f) = Polynomial.map cobleRho x.val
      have hm : Polynomial.map cobleRho (Polynomial.monomial n f) =
          Polynomial.monomial n (cobleRho f) := Polynomial.map_monomial cobleRho
      exact hm.symm.trans (congrArg (Polynomial.map cobleRho) he') }

theorem originalCobleDVRMarkedReesGradedCut_scalar (v : Fin 10 → K × K) (f : Plane K) :
    originalCobleDVRMarkedReesGradedCut K v (algebraMap (Plane K) (reesAlgebra (cobleJ v)) f) =
      algebraMap (MvPolynomial (Fin 2) K) (reesAlgebra cobleJ₀) (cobleRho f) := by
  apply Subtype.ext
  change Polynomial.map cobleRho (Polynomial.C f) = Polynomial.C (cobleRho f)
  exact Polynomial.map_C cobleRho

end EPIPaperISexticProj.E0AlgebraicSpecialization
