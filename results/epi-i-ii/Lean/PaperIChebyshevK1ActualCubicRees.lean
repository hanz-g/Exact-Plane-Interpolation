import V04PointJetMarkedReesTransport
import TauCeti.RingTheory.Ideal.AffineBlowup.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div

/-! Paper I, Section 13: the actual chosen local chart only. The geometric hypotheses specify
the original branch labels and the order-one factorization of the original cubic. No global
normalization, cohomology or rank is assumed. -/
namespace PaperIChebyshevK1ActualCubicRees

open PlanarI.V04.PointJet
noncomputable section

variable {K : Type*} [Field K]

abbrev Plane (K : Type*) [Field K] := MvPolynomial (Fin 2) K

def branch (ω : K) (k : ℕ) : K := 7 + (ω ^ k + (ω ^ k)⁻¹) / 2

def shiftedX (K : Type*) [Field K] : Polynomial K :=
  Polynomial.X - Polynomial.C 7

def chebY (K : Type*) [Field K] : Polynomial K :=
  16 * shiftedX K ^ 5 - 20 * shiftedX K ^ 3 + 5 * shiftedX K

def chebZ (K : Type*) [Field K] : Polynomial K :=
  32 * shiftedX K ^ 6 - 48 * shiftedX K ^ 4 + 18 * shiftedX K ^ 2 - 1

def coordinate (j : Fin 2) : Polynomial K :=
  if j = 0 then chebY K else chebZ K

def theta : Plane K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval coordinate

def planePoint (a : K) (j : Fin 2) : K :=
  (coordinate j).eval a

/-- The original plane line through the omitted k=2 mark, not a change of model. -/
def omittedLine : Plane K :=
  MvPolynomial.X 0 - MvPolynomial.C (1 / 2)

def planeDenominator (C : Plane K) : Plane K := omittedLine * C

def branchDenominator (Q : Polynomial K) : Polynomial K :=
  theta (omittedLine : Plane K) * Q

abbrev BranchOpen (Q : Polynomial K) := Localization.Away (branchDenominator Q)

/-- The R-algebra on the parameter open will be created from this exact map. -/
def chartBase (Q : Polynomial K) : Plane K →+* BranchOpen Q :=
  (algebraMap (Polynomial K) (BranchOpen Q)).comp
    (theta : Plane K →ₐ[K] Polynomial K).toRingHom

theorem theta_eval (a : K) (f : Plane K) :
    (theta f).eval a = MvPolynomial.eval (planePoint a) f := by
  change (Polynomial.aeval a : Polynomial K →ₐ[K] K)
      (MvPolynomial.aeval (coordinate : Fin 2 → Polynomial K) f) =
    MvPolynomial.aeval (fun i => (Polynomial.aeval a : Polynomial K →ₐ[K] K) (coordinate i)) f
  exact MvPolynomial.comp_aeval_apply (coordinate : Fin 2 → Polynomial K)
    (Polynomial.aeval a : Polynomial K →ₐ[K] K) f

theorem theta_omittedLine_eval (a : K) :
    (theta (omittedLine : Plane K)).eval a = (chebY K).eval a - 1 / 2 := by
  rw [theta_eval]
  simp [omittedLine, planePoint, coordinate]

private theorem fullCenter_membership (p : Fin 10 → Fin 2 → K)
    (hp : Function.Injective p) (f : Plane K) :
    f ∈ markedCenterIdeal p ↔ ∀ j, MvPolynomial.eval (p j) f = 0 := by
  simpa only [markedCenterIdeal, pow_one, pointIdeal, RingHom.mem_ker] using
    mem_markedFatPointIdeal_iff p hp (fun _ => 1) f

/-- A genuine Rees-algebra map for the original ten-point center at the original
Chebyshev k=1 branch. The factor hypothesis is for the *original*, dehomogenized
cubic C, not for the product by the line through the omitted k=2 mark.
The map is over chartBase and its residue is in the same field at the original root. -/
theorem actual_k1_cubic_rees_chart_residue
    (ω : K) (p : Fin 10 → Fin 2 → K) (hp : Function.Injective p)
    (keep skip : Fin 10)
    (hkeep : p keep = planePoint (branch ω 1))
    (hskip : p skip = planePoint (branch ω 2))
    (hskipY : (chebY K).eval (branch ω 2) = 1 / 2)
    (hkeepY : (chebY K).eval (branch ω 1) ≠ 1 / 2)
    (C : Plane K)
    (hC : ∀ j : Fin 10, j ≠ skip → MvPolynomial.eval (p j) C = 0)
    (Q : Polynomial K)
    (hfac : theta C = (Polynomial.X - Polynomial.C (branch ω 1)) * Q)
    (hQ : Q.eval (branch ω 1) ≠ 0) :
    let I := markedCenterIdeal p
    let s := planeDenominator C
    let D := BranchOpen Q
    letI : Algebra (Plane K) D := (chartBase Q).toAlgebra
    s ∈ I ∧
      I.map (chartBase Q) = Ideal.span {algebraMap (Plane K) D s} ∧
      I.map (chartBase Q) = Ideal.span
        {algebraMap (Polynomial K) D (Polynomial.X - Polynomial.C (branch ω 1))} ∧
      IsUnit (chartBase Q (omittedLine : Plane K)) ∧
      ∃ (L : I.affineBlowup s (Localization.Away s) →ₐ[Plane K] D)
        (ε : D →+* K),
        ε.comp (algebraMap (Polynomial K) D) = Polynomial.evalRingHom (branch ω 1) ∧
        ε.comp (chartBase Q) = MvPolynomial.eval (p keep) ∧
        ∀ (f : Plane K) (hf : f ∈ I),
          (branchDenominator Q).eval (branch ω 1) *
            ε (L ⟨TauCeti.Localization.divBy f s, Ideal.divBy_mem_affineBlowup hf⟩) =
              (theta f).derivative.eval (branch ω 1) := by
  classical
  let a := branch ω 1
  let I := markedCenterIdeal p
  let s := planeDenominator C
  let D := BranchOpen Q
  let : Algebra (Plane K) D := (chartBase Q).toAlgebra
  let j : Polynomial K →+* D := algebraMap (Polynomial K) D
  let x := j (Polynomial.X - Polynomial.C a)
  let g := j (branchDenominator Q)
  change s ∈ I ∧ I.map (chartBase Q) = Ideal.span {algebraMap (Plane K) D s} ∧
    I.map (chartBase Q) = Ideal.span {x} ∧ IsUnit (chartBase Q (omittedLine : Plane K)) ∧
    ∃ (L : I.affineBlowup s (Localization.Away s) →ₐ[Plane K] D) (ε : D →+* K),
      ε.comp j = Polynomial.evalRingHom a ∧ ε.comp (chartBase Q) = MvPolynomial.eval (p keep) ∧
      ∀ (f : Plane K) (hf : f ∈ I),
        (branchDenominator Q).eval a *
          ε (L ⟨TauCeti.Localization.divBy f s, Ideal.divBy_mem_affineBlowup hf⟩) =
            (theta f).derivative.eval a
  have h_keep : p keep = planePoint a := hkeep
  have hs : s ∈ I := by
    apply (fullCenter_membership p hp s).2
    intro i
    change MvPolynomial.eval (p i) (omittedLine * C) = 0
    rw [map_mul]
    by_cases e : i = skip
    · subst i
      have hv : p skip 0 = (1 / 2 : K) := by
        rw [hskip]
        change ((if (0 : Fin 2) = 0 then chebY K else chebZ K)).eval (branch ω 2) = 1 / 2
        rw [ite_eq_left rfl]
        exact hskipY
      simp [omittedLine, hv]
    · rw [hC i e, mul_zero]
  have hg_eval : (branchDenominator Q).eval a ≠ 0 := by
    rw [branchDenominator, Polynomial.eval_mul, theta_omittedLine_eval]
    exact mul_ne_zero (sub_ne_zero.mpr hkeepY) hQ
  have hg : branchDenominator Q ≠ 0 := by
    intro hzero
    exact hg_eval (by rw [hzero, Polynomial.eval_zero])
  let : IsDomain D := Localization.Away.isDomain hg
  have hunit : IsUnit g := IsLocalization.Away.algebraMap_isUnit (branchDenominator Q)
  have hinj : Function.Injective j :=
    IsLocalization.injective D (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  have hx : x ≠ 0 := by
    change j (Polynomial.X - Polynomial.C a) ≠ 0
    intro hz
    apply Polynomial.X_sub_C_ne_zero a
    exact hinj (hz.trans (map_zero j).symm)
  have hs_base : chartBase Q s = x * g := by
    change j (theta (omittedLine * C)) = x * g
    rw [map_mul, hfac]
    change j (theta omittedLine * ((Polynomial.X - Polynomial.C a) * Q)) =
      j (Polynomial.X - Polynomial.C a) * j (theta omittedLine * Q)
    simp only [map_mul]
    ac_rfl
  have hdiv (f : Plane K) (hf : f ∈ I) :
      Polynomial.X - Polynomial.C a ∣ theta f := by
    apply Polynomial.dvd_iff_isRoot.mpr
    change (theta f).eval a = 0
    rw [theta_eval, ← h_keep]
    exact (fullCenter_membership p hp f).1 hf keep
  have hdown : I.map (chartBase Q) ≤ Ideal.span {algebraMap (Plane K) D s} := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    change chartBase Q f ∈ Ideal.span {chartBase Q s}
    obtain ⟨F, hF⟩ := hdiv f hf
    obtain ⟨u, hu⟩ := hunit
    have hF_base : chartBase Q f = x * j F := by
      change j (theta f) = j (Polynomial.X - Polynomial.C a) * j F
      rw [hF, map_mul]
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨j F * (↑(u⁻¹) : D), ?_⟩
    rw [hF_base, hs_base, ← hu]
    calc
      j F * (↑(u⁻¹) : D) * (x * (u : D)) = x * j F * ((↑(u⁻¹) : D) * (u : D)) := by ac_rfl
      _ = x * j F := by simp
  have hup : Ideal.span {algebraMap (Plane K) D s} ≤ I.map (chartBase Q) := by
    apply (Ideal.span_singleton_le_iff_mem (I.map (chartBase Q))).2
    exact Ideal.mem_map_of_mem (chartBase Q) hs
  have hId : I.map (chartBase Q) = Ideal.span {algebraMap (Plane K) D s} :=
    le_antisymm hdown hup
  have hXId : I.map (chartBase Q) = Ideal.span {x} := by
    rw [hId]
    change Ideal.span {chartBase Q s} = Ideal.span {x}
    rw [hs_base, Ideal.span_singleton_mul_right_unit hunit]
  have hLineUnit : IsUnit (chartBase Q (omittedLine : Plane K)) := by
    change IsUnit (j (theta omittedLine))
    exact IsLocalization.Away.isUnit_of_dvd (S := D) (branchDenominator Q) ⟨Q, rfl⟩
  have hreg : IsLeftRegular (algebraMap (Plane K) D s) := by
    have hn : chartBase Q s ≠ 0 := by rw [hs_base]; exact mul_ne_zero hx hunit.ne_zero
    change (fun d : D => (chartBase Q s) * d).Injective
    intro z w h
    exact mul_left_cancel₀ hn h
  let L : I.affineBlowup s (Localization.Away s) →ₐ[Plane K] D :=
    Ideal.affineBlowupLift I s (Localization.Away s) hdown hreg
  have hunit_eval : IsUnit (Polynomial.evalRingHom a (branchDenominator Q)) :=
    isUnit_iff_ne_zero.mpr hg_eval
  let ε : D →+* K :=
    IsLocalization.Away.lift (S := D) (g := Polynomial.evalRingHom a) (branchDenominator Q) hunit_eval
  have he_comp : ε.comp j = Polynomial.evalRingHom a :=
    IsLocalization.Away.lift_comp (S := D) (g := Polynomial.evalRingHom a) (branchDenominator Q) hunit_eval
  have he_eval (f : Polynomial K) : ε (j f) = f.eval a :=
    DFunLike.congr_fun he_comp f
  refine ⟨hs, hId, hXId, hLineUnit, L, ε, he_comp, ?_, ?_⟩
  · apply RingHom.ext
    intro f
    change ε (j (theta f)) = MvPolynomial.eval (p keep) f
    rw [he_eval, theta_eval, ← h_keep]
  · intro f hf
    obtain ⟨F, hF⟩ := hdiv f hf
    let w : I.affineBlowup s (Localization.Away s) :=
      ⟨TauCeti.Localization.divBy f s, Ideal.divBy_mem_affineBlowup hf⟩
    have hmul := Ideal.algebraMap_mul_algHom_divBy L hf
    change chartBase Q s * L w = chartBase Q f at hmul
    have hF_base : chartBase Q f = x * j F := by
      change j (theta f) = j (Polynomial.X - Polynomial.C a) * j F
      rw [hF, map_mul]
    rw [hs_base, hF_base, mul_assoc] at hmul
    have hcancel : g * L w = j F := mul_left_cancel₀ hx hmul
    have hres : (branchDenominator Q).eval a * ε (L w) = F.eval a := by
      have h := congrArg (fun t : D => ε t) hcancel
      change ε (j (branchDenominator Q) * L w) = ε (j F) at h
      simpa only [map_mul, he_eval] using h
    change (branchDenominator Q).eval a * ε (L w) = (theta f).derivative.eval a
    rw [hres, hF, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C]
    simp

end
end PaperIChebyshevK1ActualCubicRees
