/- The line-kernel comparison below is adapted from HomogeneousSystem.lean in hanz-g/Homogeneous-SHGH36 v1.1.0 (Apache-2.0, see LICENSES/Apache-2.0.txt). -/
import EPIPaperIExplicitForms
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Moving a finite configuration into one chart, including points on X₀ = 0.
The change of coordinates preserves ordinary powers of the homogeneous point ideals. -/
namespace EPI.I_II.Explicit.Minimum
noncomputable section
set_option autoImplicit false
open MvPolynomial
variable {K : Type*} [Field K]

def move (a b : K) (x : Fin 3 → K) : Fin 3 → K :=
  ![x 0 + a * x 1 + b * x 2, x 1, x 2]

theorem back (a b : K) (x : Fin 3 → K) : move (-a) (-b) (move a b x) = x := by
  funext j
  fin_cases j <;> simp [move]
  ring

theorem move_ne (a b : K) {x : Fin 3 → K} (hx : x ≠ 0) : move a b x ≠ 0 := by
  intro h
  apply hx
  rw [← back a b x, h]
  funext j
  fin_cases j <;> simp [move]

/-- Avoid at most ten bad slopes twice, first on the line X₂ = 0 and then off it. -/
theorem exists_chart [Infinite K] (x : Fin 10 → Fin 3 → K) (hx : ∀ i, x i ≠ 0) :
    ∃ a b : K, ∀ i, move a b (x i) 0 ≠ 0 := by
  obtain ⟨a, ha⟩ := (Set.finite_range (fun i => -x i 0 / x i 1)).exists_notMem
  obtain ⟨b, hb⟩ := (Set.finite_range (fun i => -(x i 0 + a * x i 1) / x i 2)).exists_notMem
  refine ⟨a, b, fun i h => ?_⟩
  change x i 0 + a * x i 1 + b * x i 2 = 0 at h
  by_cases h₂ : x i 2 = 0
  · rw [h₂, mul_zero, add_zero] at h
    by_cases h₁ : x i 1 = 0
    · rw [h₁, mul_zero, add_zero] at h
      apply hx i
      funext j
      fin_cases j <;> first | exact h | exact h₁ | exact h₂
    exact ha ⟨i, (div_eq_iff h₁).mpr (eq_neg_of_add_eq_zero_right h).symm⟩
  exact hb ⟨i, (div_eq_iff h₂).mpr (eq_neg_of_add_eq_zero_right h).symm⟩

private def lineRestriction (x : Fin 3 → K) : Ternary K →ₐ[K] Polynomial K :=
  aeval fun i => Polynomial.C (x i) * Polynomial.X

/-- The minor ideal is exactly the kernel of substitution on the represented line. -/
private theorem homogeneousPointIdeal_eq_ker {x : Fin 3 → K} (hx : x ≠ 0) :
    homogeneousPointIdeal x = RingHom.ker (lineRestriction x).toRingHom := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨⟨i,j⟩, rfl⟩
    change lineRestriction x (C (x i) * X j - C (x j) * X i) = 0
    rw [lineRestriction, map_sub, map_mul, map_mul, aeval_C, aeval_C,
      Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, aeval_X, aeval_X]
    simp only [Algebra.algebraMap_self_apply]
    ring
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  let Q := Ideal.Quotient.mkₐ K (homogeneousPointIdeal x)
  let S : Polynomial K →ₐ[K] Ternary K := Polynomial.aeval (C (x i)⁻¹ * X i)
  have he : Q = (Q.comp S).comp (lineRestriction x) := by
    apply MvPolynomial.algHom_ext
    intro j
    dsimp only [S]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, lineRestriction, aeval_X, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq, ← mul_assoc, ← map_mul,
      ← div_eq_mul_inv]
    exact Ideal.Quotient.eq.mpr (homogeneousPointIdeal_mem hi j)
  intro f hf
  change lineRestriction x f = 0 at hf
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Q f = 0
  rw [he, AlgHom.comp_apply, hf, map_zero]

/-- Pullback by the inverse shear, sending equations of x to equations of move a b x. -/
def transport (a b : K) : Ternary K →ₐ[K] Ternary K :=
  aeval (![X 0 - C a * X 1 - C b * X 2, X 1, X 2] : Fin 3 → Ternary K)

theorem inverse (a b : K) (F : Ternary K) :
    transport (-a) (-b) (transport a b F) = F := by
  have h : (transport (-a) (-b)).comp (transport a b) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j <;> simp [transport, MvPolynomial.algebraMap_eq]
    ring
  exact DFunLike.congr_fun h F

theorem transport_hom (a b : K) {F : Ternary K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (transport a b F).IsHomogeneous d := by
  let t : Fin 3 → Ternary K := ![X 0 - C a * X 1 - C b * X 2, X 1, X 2]
  have ht (j : Fin 3) : (t j).IsHomogeneous 1 := by
    fin_cases j
    · exact ((isHomogeneous_X _ _).sub (isHomogeneous_C_mul_X _ _)).sub
        (isHomogeneous_C_mul_X _ _)
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
  have hs := hF.aeval t ht
  rw [one_mul] at hs
  exact hs

theorem transport_order (a b : K) {x : Fin 3 → K} (hx : x ≠ 0)
    {F : Ternary K} {m : ℕ} (h : F ∈ homogeneousPointIdeal x ^ m) :
    transport a b F ∈ homogeneousPointIdeal (move a b x) ^ m := by
  have line : (lineRestriction (move a b x)).comp (transport a b) = lineRestriction x := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j <;> simp [transport, lineRestriction, move]
    ring
  have sub : homogeneousPointIdeal x ≤
      Ideal.comap (transport a b).toRingHom (homogeneousPointIdeal (move a b x)) := by
    rw [homogeneousPointIdeal_eq_ker hx, homogeneousPointIdeal_eq_ker (move_ne a b hx)]
    intro f hf
    change (lineRestriction (move a b x)).comp (transport a b) f = 0
    rw [line]
    exact hf
  exact Ideal.le_comap_pow _ m (Ideal.pow_right_mono sub m h)

private theorem transport_mem (a b : K) {x : Fin 10 → Fin 3 → K} (hx : ∀ i, x i ≠ 0)
    {q : Fin 10 → ℕ} {d : ℕ} {F : Ternary K} (h : F ∈ homogeneousSystem x q d) :
    transport a b F ∈ homogeneousSystem (move a b ∘ x) q d := by
  obtain ⟨hh, ho⟩ := mem_homogeneousSystem.mp h
  exact mem_homogeneousSystem.mpr
    ⟨transport_hom a b hh, fun i => transport_order a b (hx i) (ho i)⟩

theorem rank_move (a b : K) {x : Fin 10 → Fin 3 → K} (hx : ∀ i, x i ≠ 0)
    (q : Fin 10 → ℕ) (d : ℕ) :
    Module.finrank K (homogeneousSystem x q d) =
      Module.finrank K (homogeneousSystem (move a b ∘ x) q d) := by
  let L : homogeneousSystem x q d →ₗ[K] homogeneousSystem (move a b ∘ x) q d :=
    ((transport a b).toLinearMap.domRestrict _).codRestrict _ fun F =>
      transport_mem a b hx F.property
  have hj : Function.Bijective L := by
    constructor
    · intro F G he
      exact Subtype.ext (Function.LeftInverse.injective (inverse a b) (congrArg Subtype.val he))
    · intro G
      have h := transport_mem (-a) (-b) (x := move a b ∘ x)
        (fun i => move_ne a b (hx i)) G.property
      rw [show move (-a) (-b) ∘ (move a b ∘ x) = x from funext fun i => back a b (x i)] at h
      refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
      change transport a b (transport (-a) (-b) G.val) = G.val
      simpa only [neg_neg] using inverse (-a) (-b) G.val
  exact (LinearEquiv.ofBijective L hj).finrank_eq

def formEquiv (a b : K) (d : ℕ) :
    ↥(homogeneousSubmodule (Fin 3) K d) ≃ₗ[K] ↥(homogeneousSubmodule (Fin 3) K d) where
  toFun F := ⟨transport a b F.val, transport_hom a b F.property⟩
  invFun F := ⟨transport (-a) (-b) F.val, transport_hom (-a) (-b) F.property⟩
  left_inv F := Subtype.ext (inverse a b F.val)
  right_inv F := Subtype.ext (by simpa only [neg_neg] using inverse (-a) (-b) F.val)
  map_add' F G := Subtype.ext (map_add (transport a b) F.val G.val)
  map_smul' r F := Subtype.ext (map_smul (transport a b) r F.val)

theorem affine_transport (a b : K) (F : Ternary K) :
    EPI.Incidence.Coble.affine (transport a b F) =
      aeval (![1 - C a * X 0 - C b * X 1, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) K) F := by
  have h : (EPI.Incidence.Coble.affine (K := K)).comp (transport a b) =
      aeval (![1 - C a * X 0 - C b * X 1, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [EPI.Incidence.Coble.affine, transport, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun h F

end
end EPI.I_II.Explicit.Minimum
