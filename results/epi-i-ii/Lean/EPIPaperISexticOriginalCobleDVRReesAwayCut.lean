import EPIPaperISexticOriginalCobleDVRMarkedReesKernel
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-! Every genuine chart in the first relative Coble Rees algebra
specializes by the principal same coefficient τ. This includes a chart
whose homogeneous denominator specializes to zero. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CriticalActualRelativeTenMarkCenter HomogeneousLocalization EPIOneMarkedRees
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

local notation "L" => Plane K
local notation "L₀" => MvPolynomial (Fin 2) K
local notation "J" => center (originalCobleDVRMarkedArc K v)
local notation "J₀" => OriginalCobleOldCoordinateCenter K
local notation "T" => reesAlgebra J
local notation "T₀" => reesAlgebra J₀
local notation "G" => reesAlgebra.grade J
local notation "G₀" => reesAlgebra.grade J₀
local notation "F" => originalCobleDVRMarkedReesGradedCut K v
local notation "t" => (MvPolynomial.C (PowerSeries.X : PowerSeries K) : Plane K)
local notation "tC" => originalCobleDVRMarkedReesTau K v
local notation "ρ" => MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))

def originalCobleDVRReesAwayCoeff (s : T) : L →+* Away G s :=
  @algebraMap L (Away G s) _ _
    (HomogeneousLocalization.algebra (R := L) (A := T) (ι := ℕ) G (Submonoid.powers s))

def originalCobleOldReesAwayCoeff (s₀ : T₀) : L₀ →+* Away G₀ s₀ :=
  @algebraMap L₀ (Away G₀ s₀) _ _
    (HomogeneousLocalization.algebra (R := L₀) (A := T₀) (ι := ℕ) G₀ (Submonoid.powers s₀))

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleDVRReesAffineCut_kernel :
    RingHom.ker ρ = Ideal.span ({t} : Set L) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy⟩ := originalCobleDVRPolynomialCut_divides K x (RingHom.mem_ker.mp hx)
    exact Ideal.mem_span_singleton.mpr ⟨y,hy.symm⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    apply RingHom.mem_ker.mpr
    rw [map_mul, MvPolynomial.map_C, PowerSeries.constantCoeff_X, map_zero, zero_mul]

private theorem principal_tau_homogeneous {a : T} {m : ℕ} (ha : a ∈ G m) (hz : F a = 0) :
    ∃ b ∈ G m, a = tC*b := by
  have hk : a ∈ RingHom.ker (originalCobleDVRMarkedReesGradedCut K v).toRingHom := RingHom.mem_ker.mpr hz
  rw [originalCobleDVRMarkedReesGradedCut_kernel K v] at hk
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hk
  let c : L := b.val.coeff m
  have hc : c ∈ J^m := (mem_reesAlgebra_iff J _).mp b.property m
  let bm : T := ⟨Polynomial.monomial m c, reesAlgebra.monomial_mem.mpr hc⟩
  have hbm : bm ∈ G m := reesAlgebra.monomial_mem_grade hc
  refine ⟨bm, hbm, ?_⟩
  have h := congrArg (fun z : T => z.val.coeff m) hb
  change a.val.coeff m = (Polynomial.C t * b.val).coeff m at h
  have hcoeff : a.val.coeff m = t*c := by simpa only [Polynomial.coeff_C_mul] using h
  apply Subtype.ext
  change a.val = Polynomial.C t * Polynomial.monomial m c
  have ha' : Polynomial.monomial m (a.val.coeff m) = a.val :=
    reesAlgebra.mem_grade_iff_monomial_coeff.mp ha
  exact ha'.symm.trans ((congrArg (Polynomial.monomial m) hcoeff).trans
    (by rw [Polynomial.C_mul_monomial]))

private theorem away_tau_zero {s : T} {d : ℕ} (hs : s ∈ G d) :
    Away.map F s (originalCobleDVRReesAwayCoeff K v s t) = 0 := by
  let _ : Algebra L (Away G s) :=
    HomogeneousLocalization.algebra (R := L) (A := T) (ι := ℕ) G (Submonoid.powers s)
  have hmem : tC ∈ RingHom.ker (originalCobleDVRMarkedReesGradedCut K v).toRingHom := by
    rw [originalCobleDVRMarkedReesGradedCut_kernel K v]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hz : F tC = 0 := RingHom.mem_ker.mp hmem
  change Away.map F s (algebraMap L (Away G s) t) = 0
  rw [← Away.mk_zero_eq_algebraMap hs t, Away.map_mk]
  apply val_injective (Submonoid.powers (F s))
  rw [Away.val_mk, val_zero, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  have hz' : F (algebraMap L T t) = 0 := hz
  exact ⟨1, by rw [hz', mul_zero]⟩

theorem originalCobleDVRReesAwayCut_kernel {s : T} {d : ℕ} (hs : s ∈ G d) :
    RingHom.ker (Away.map F s) =
      Ideal.span ({originalCobleDVRReesAwayCoeff K v s t} : Set (Away G s)) := by
  let _ : Algebra L (Away G s) :=
    HomogeneousLocalization.algebra (R := L) (A := T) (ι := ℕ) G (Submonoid.powers s)
  apply le_antisymm
  · intro x hx
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective G hs x
    have hz0 : Away.map F s (Away.mk G hs n a ha) = 0 := RingHom.mem_ker.mp hx
    rw [Away.map_mk] at hz0
    have hz := congrArg (fun w : Away G₀ (F s) => w.val) hz0
    rw [Away.val_mk, val_zero, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨⟨_, r, rfl⟩, hr⟩ := hz
    have hd : F (a * s^r) = 0 := by
      rw [map_mul, map_pow, mul_comm]
      exact hr
    have hp : a * s^r ∈ G ((n + r) • d) := by
      rw [add_nsmul]
      exact SetLike.mul_mem_graded ha (SetLike.pow_mem_graded r hs)
    obtain ⟨b, hb, he⟩ := principal_tau_homogeneous K v hp hd
    let am : G ((n + r) • d) := ⟨a * s^r, hp⟩
    let bm : G ((n + r) • d) := ⟨b, hb⟩
    let m : G ((n + r) • d) →ₗ[L] Away G s := Away.mkLinearMap hs (n + r)
    have hscalar : am = t • bm := by
      apply Subtype.ext
      change a * s^r = t • b
      exact he.trans (Algebra.smul_def t b).symm
    have hprod : Away.mk G hs (n + r) (a * s^r) hp =
        originalCobleDVRReesAwayCoeff K v s t * Away.mk G hs (n + r) b hb := by
      calc
        _ = m am := (Away.mkLinearMap_apply hs (n + r) am).symm
        _ = m (t • bm) := congrArg (fun z => m z) hscalar
        _ = t • m bm := map_smul m t bm
        _ = _ := (Algebra.smul_def t (m bm)).trans
          (congrArg (fun y : Away G s => originalCobleDVRReesAwayCoeff K v s t * y)
            (Away.mkLinearMap_apply hs (n + r) bm))
    exact Ideal.mem_span_singleton.mpr
      ⟨Away.mk G hs (n + r) b hb, (Away.mk_mul_pow_cancel hs n r ha hp).symm.trans hprod⟩
  · intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    apply RingHom.mem_ker.mpr
    rw [map_mul, away_tau_zero K v hs]
    exact zero_mul ((Away.map F s b) : Away G₀ (F s))

end EPIPaperISexticProj.E0AlgebraicSpecialization
