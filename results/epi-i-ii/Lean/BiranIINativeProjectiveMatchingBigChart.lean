import BiranIINativeMatrixMovedMatchingRankOpen
import BiranIINativeProjectiveMatrixMatching

/-! The actual original PGL₂ big chart uses the representatives C=1
with three literal coordinates A,B,D. The good principal open is not
assumed to descend from a particular minor: restrict the already
nonzero genuine matrix rank-open polynomial along the normalized
chart with fixed nonzero representative scalars from its good point.
The actual scalar-invariant matching dimension then descends. -/
namespace BiranII.NativeProjectiveMatchingBigChart
open BiranII BiranII.NativeMatrixMovedJetRows BiranII.NativeMatrixMovedMatchingBlock
open BiranII.NativeMatrixMovedTraceInvariants BiranII.NativeMatrixMovedMatchingMinimum
open BiranII.NativeMatrixMovedMatchingRankOpen BiranII.NativeProjectiveMatrixMatching
open LinearMap Module
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v w z z'
variable {k : Type u} [Field k]
variable {ι : Type v}

abbrev ProjectiveMotionVariable (ι : Type v) := ι × Fin 3
abbrev ProjectiveMotionRing (k : Type u) [CommRing k] (ι : Type v) :=
  MvPolynomial (ProjectiveMotionVariable ι) k

def normalizedMotionEntry (a : MotionVariable ι) : ProjectiveMotionRing k ι :=
  if a.2.1 = 0 then
    if a.2.2 = 0 then MvPolynomial.X (a.1,0) else MvPolynomial.X (a.1,1)
  else if a.2.2 = 0 then 1 else MvPolynomial.X (a.1,2)

def normalizedMotionMatrix (x : ProjectiveMotionVariable ι → k) : MotionVariable ι → k :=
  fun a => MvPolynomial.eval x (normalizedMotionEntry a)

def normalizeMotionCoordinates (q : MotionVariable ι → k) : ProjectiveMotionVariable ι → k :=
  fun a => (q (a.1,1,0))⁻¹ *
    if a.2 = 0 then q (a.1,0,0) else if a.2 = 1 then q (a.1,0,1) else q (a.1,1,1)

theorem actual_normalizedMotionMatrix_readback (q : MotionVariable ι → k)
    (hC : ∀ i,q (i,1,0) ≠ 0) :
    normalizedMotionMatrix (normalizeMotionCoordinates q) =
      scaleMotionMatrix (fun i => (q (i,1,0))⁻¹) q := by
  funext a
  rcases a with ⟨i,r,c⟩
  fin_cases r <;> fin_cases c <;>
    simp [normalizedMotionMatrix,normalizedMotionEntry,normalizeMotionCoordinates,scaleMotionMatrix]
  exact (inv_mul_cancel₀ (hC i)).symm

theorem actual_normalizedMotionMatrix_unique
    (x y : ProjectiveMotionVariable ι → k) (ρ : ι → k)
    (h : normalizedMotionMatrix x = scaleMotionMatrix ρ (normalizedMotionMatrix y)) :
    x = y := by
  have hρ (i : ι) : ρ i = 1 := by
    have he := congrFun h (i,1,0)
    simpa [normalizedMotionMatrix,normalizedMotionEntry,scaleMotionMatrix] using he.symm
  funext a
  rcases a with ⟨i,j⟩
  fin_cases j
  · have he := congrFun h (i,0,0)
    simpa [normalizedMotionMatrix,normalizedMotionEntry,scaleMotionMatrix,hρ i] using he
  · have he := congrFun h (i,0,1)
    simpa [normalizedMotionMatrix,normalizedMotionEntry,scaleMotionMatrix,hρ i] using he
  · have he := congrFun h (i,1,1)
    simpa [normalizedMotionMatrix,normalizedMotionEntry,scaleMotionMatrix,hρ i] using he

theorem actual_scaled_normalizedMotionMatrix_recover (q : MotionVariable ι → k)
    (hC : ∀ i,q (i,1,0) ≠ 0) :
    scaleMotionMatrix (fun i => q (i,1,0))
      (normalizedMotionMatrix (normalizeMotionCoordinates q)) = q := by
  rw [actual_normalizedMotionMatrix_readback q hC]
  funext a
  simp [scaleMotionMatrix,← mul_assoc,mul_inv_cancel₀ (hC a.1)]

def projectiveChartPolynomial (ρ : ι → k) (δ : MotionRing k ι) :
    ProjectiveMotionRing k ι :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun a => MvPolynomial.C (ρ a.1) * normalizedMotionEntry a) δ

theorem actual_projectiveChartPolynomial_eval (ρ : ι → k) (δ : MotionRing k ι)
    (x : ProjectiveMotionVariable ι → k) :
    MvPolynomial.eval x (projectiveChartPolynomial ρ δ) =
      MvPolynomial.eval (scaleMotionMatrix ρ (normalizedMotionMatrix x)) δ := by
  change ((MvPolynomial.eval x).comp (MvPolynomial.eval₂Hom MvPolynomial.C
    (fun a => MvPolynomial.C (ρ a.1) * normalizedMotionEntry a))) δ = _
  rw [MvPolynomial.comp_eval₂Hom]
  have hC : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id k := by
    ext a
    simp
  rw [hC]
  have hEntry :
      (fun a => MvPolynomial.eval x (MvPolynomial.C (ρ a.1) * normalizedMotionEntry a)) =
        scaleMotionMatrix ρ (normalizedMotionMatrix x) := by
    funext a
    change MvPolynomial.eval x (MvPolynomial.C (ρ a.1) * normalizedMotionEntry a) =
      ρ a.1 * MvPolynomial.eval x (normalizedMotionEntry a)
    rw [map_mul,MvPolynomial.eval_C]
  change MvPolynomial.eval₂Hom (RingHom.id k)
      (fun a => MvPolynomial.eval x (MvPolynomial.C (ρ a.1) * normalizedMotionEntry a)) δ =
    MvPolynomial.eval₂Hom (RingHom.id k) (scaleMotionMatrix ρ (normalizedMotionMatrix x)) δ
  exact congrArg (fun q : MotionVariable ι → k => MvPolynomial.eval₂Hom (RingHom.id k) q δ) hEntry

theorem actual_normalizedMotionMatrix_big_cell_of_scaled
    (x : ProjectiveMotionVariable ι → k) (ρ : ι → k)
    (h : originalMotionBigCell (scaleMotionMatrix ρ (normalizedMotionMatrix x))) :
    originalMotionBigCell (normalizedMotionMatrix x) := by
  intro i
  refine ⟨by simp [normalizedMotionMatrix,normalizedMotionEntry],?_⟩
  intro hz
  apply (h i).2
  calc
    _ = (ρ i)^2 *
        (normalizedMotionMatrix x (i,0,0)*normalizedMotionMatrix x (i,1,1)-
          normalizedMotionMatrix x (i,0,1)*normalizedMotionMatrix x (i,1,0)) := by
          simp only [scaleMotionMatrix]
          ring
    _ = 0 := by rw [hz,mul_zero]

variable [IsAlgClosed k] [CharZero k]
variable [Fintype ι] [DecidableEq ι] {J : ι → Type w}
variable [∀ i,Fintype (J i)]
variable {V : Type z} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable {B : Type z'} [Fintype B]

theorem actual_original_projective_matching_dense_big_chart
    (b : Module.Basis B k V) (d : ι → ℕ) (n : ∀ i,J i → ℕ) (p : ∀ i,J i → k × k)
    (r : ∀ i,V →ₗ[k] Layer k (d i)) [DecidableEq (MatchingColumn B d)] :
    ∃ (x₀ : ProjectiveMotionVariable ι → k) (Δ : ProjectiveMotionRing k ι),
      MvPolynomial.eval x₀ Δ ≠ 0 ∧
      Dense (PrimeSpectrum.basicOpen Δ : Set (PrimeSpectrum (ProjectiveMotionRing k ι))) ∧
      originalMotionBigCell (normalizedMotionMatrix x₀) ∧
      bestCorner (outerCount r) (fun i => (fixedTraceCodim d n p i : ℤ)) Finset.univ ∅
        ((matrixMovedSeamDim d n p r (normalizedMotionMatrix x₀) : ℤ) -
          ∑ i,(fixedTraceBeta d n p i : ℤ)) ∧
      (∀ q : MotionVariable ι → k,
        matrixMovedSeamDim d n p r (normalizedMotionMatrix x₀) ≤ matrixMovedSeamDim d n p r q) ∧
      (∀ x : ProjectiveMotionVariable ι → k, MvPolynomial.eval x Δ ≠ 0 →
        originalMotionBigCell (normalizedMotionMatrix x) ∧
        matrixMovedSeamDim d n p r (normalizedMotionMatrix x) =
          matrixMovedSeamDim d n p r (normalizedMotionMatrix x₀)) := by
  obtain ⟨q₀,δ,hq₀,hδ₀,_hDense,hBest,hMin,hGood⟩ :=
    actual_original_matrix_matching_dense_minimum b d n p r
  let ρ (i : ι) := q₀ (i,1,0)
  have hρ : ∀ i,ρ i ≠ 0 := fun i => (hq₀ i).1
  let x₀ := normalizeMotionCoordinates q₀
  let Δ := projectiveChartPolynomial ρ δ
  have hRec : scaleMotionMatrix ρ (normalizedMotionMatrix x₀) = q₀ :=
    actual_scaled_normalizedMotionMatrix_recover q₀ hρ
  have hΔ : MvPolynomial.eval x₀ Δ ≠ 0 := by
    rw [show Δ = projectiveChartPolynomial ρ δ from rfl,actual_projectiveChartPolynomial_eval,hRec]
    exact hδ₀
  have hBig : originalMotionBigCell (normalizedMotionMatrix x₀) :=
    actual_normalizedMotionMatrix_big_cell_of_scaled x₀ ρ (by rw [hRec]; exact hq₀)
  have hEq : matrixMovedSeamDim d n p r (normalizedMotionMatrix x₀) =
      matrixMovedSeamDim d n p r q₀ := by
    rw [← hRec]
    exact (actual_projective_matrix_matching_well_defined d n p r ρ hρ _).symm
  let pt : PrimeSpectrum (ProjectiveMotionRing k ι) :=
    ⟨RingHom.ker (MvPolynomial.eval x₀),RingHom.ker_isPrime _⟩
  have hmem : pt ∈ PrimeSpectrum.basicOpen Δ :=
    (PrimeSpectrum.mem_basicOpen Δ pt).mpr hΔ
  refine ⟨x₀,Δ,hΔ,(PrimeSpectrum.basicOpen Δ).isOpen.dense ⟨pt,hmem⟩,hBig,?_,?_,?_⟩
  · rw [hEq]
    exact hBest
  · intro q
    rw [hEq]
    exact hMin q
  · intro x hx
    change MvPolynomial.eval x (projectiveChartPolynomial ρ δ) ≠ 0 at hx
    rw [actual_projectiveChartPolynomial_eval] at hx
    obtain ⟨hb,he⟩ := hGood (scaleMotionMatrix ρ (normalizedMotionMatrix x)) hx
    refine ⟨actual_normalizedMotionMatrix_big_cell_of_scaled x ρ hb,?_⟩
    calc
      _ = matrixMovedSeamDim d n p r (scaleMotionMatrix ρ (normalizedMotionMatrix x)) :=
        (actual_projective_matrix_matching_well_defined d n p r ρ hρ _).symm
      _ = matrixMovedSeamDim d n p r q₀ := he
      _ = _ := hEq.symm

end
end BiranII.NativeProjectiveMatchingBigChart
