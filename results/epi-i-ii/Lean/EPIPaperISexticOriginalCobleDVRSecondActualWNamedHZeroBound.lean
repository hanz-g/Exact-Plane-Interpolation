import EPIPaperISexticOriginalCobleDVRSecondActualWNamedHZeroEdgeEquations
import EPIProductTwistLaurentBounds
import EPIProductTwistCoefficientBox

/-! Every actual global section of the literal named W line reads
as a polynomial in the bounded box. In negative horizontal degree
the actual named H0 vanishes. No actual extending Hom hypotheses. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPIPaperI.CobleSecondBlowupChart OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open LaurentPolynomial EPI.ProductTwistLaurentBounds EPI.ProductTwistCoefficientBox
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev C₀ (p : Cell.{u}) := C K (v K) (z K) p
private abbrev M (h : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K (v K) (z K) h q
private abbrev c (i j : Fin 2) : Cell.{u} := (⟨i⟩,⟨j⟩)
abbrev originalActualWNamedFiniteCell : Cell.{u} := c 1 0
private abbrev R (h : ℤ) (q : ℕ) (i j : Fin 2) := originalActualWNamedHZeroCellCoordinate K h q (c i j)

private theorem actual_global_section_two_restrictions {X : Scheme.{u}} (M : X.Modules)
    (U V T : X.Opens) (h : T≤U) (h' : T≤V) (s : Γ(M,⊤)) :
    M.presheaf.map (homOfLE h).op (M.presheaf.map U.leTop.op s)=
      M.presheaf.map (homOfLE h').op (M.presheaf.map V.leTop.op s) := by
  exact (ConcreteCategory.congr_hom (M.presheaf.map_comp U.leTop.op (homOfLE h).op) s).symm.trans
    ((congrArg (fun j : T ⟶ ⊤ => M.presheaf.map j.op s) (Subsingleton.elim _ _)).trans
      (ConcreteCategory.congr_hom (M.presheaf.map_comp V.leTop.op (homOfLE h').op) s))

theorem original_actual_W_named_global_horizontal_match (h : ℤ) (q : ℕ)
    (i j : Fin 2) (s : Γ(M K h q,⊤)) :
    (R K h q i j s).map Polynomial.toLaurent =
      (R K h q i.rev j s).map (inversePolynomialCoordinate K) * Polynomial.C (T h) := by
  let U := originalActualEulerSeamHOpen K i j
  let p := c i j
  let p' := c i.rev j
  have hR := actual_global_section_two_restrictions (M K h q)
    (C₀ K p) (C₀ K p') U inf_le_left inf_le_right s
  exact (original_actual_W_named_polynomial_horizontal_agree_iff K h q i j (R K h q i j s)
    (R K h q i.rev j s)).mp
      ((congrArg ((M K h q).presheaf.map (homOfLE (show U≤C₀ K p from inf_le_left)).op).hom
        (original_actual_W_named_polynomial_section_of_global_coordinate K h q p s)).trans
        (hR.trans (congrArg ((M K h q).presheaf.map (homOfLE (show U≤C₀ K p' from inf_le_right)).op).hom
          (original_actual_W_named_polynomial_section_of_global_coordinate K h q p' s).symm)))

theorem original_actual_W_named_global_vertical_match (h : ℤ) (q : ℕ)
    (i j : Fin 2) (s : Γ(M K h q,⊤)) :
    (R K h q i j s).toLaurent =
      LaurentPolynomial.invert (R K h q i j.rev s).toLaurent * T (q:ℤ) := by
  let U := originalActualEulerSeamVOpen K i j
  let p := c i j
  let p' := c i j.rev
  have hR := actual_global_section_two_restrictions (M K h q)
    (C₀ K p) (C₀ K p') U inf_le_left inf_le_right s
  exact (original_actual_W_named_polynomial_vertical_agree_iff K h q i j (R K h q i j s)
    (R K h q i j.rev s)).mp
      ((congrArg ((M K h q).presheaf.map (homOfLE (show U≤C₀ K p from inf_le_left)).op).hom
        (original_actual_W_named_polynomial_section_of_global_coordinate K h q p s)).trans
        (hR.trans (congrArg ((M K h q).presheaf.map (homOfLE (show U≤C₀ K p' from inf_le_right)).op).hom
          (original_actual_W_named_polynomial_section_of_global_coordinate K h q p' s).symm)))

theorem original_actual_W_named_HZero_mem_coefficient_box (h q : ℕ) (s : Γ(M K h q,⊤)) :
    R K h q 1 0 s∈coefficientBox K h q := by
  rw [mem_coefficientBox_iff]
  intro i j hij
  exact product_twist_coeff_zero_of_outside (R K h q 1 0 s) (R K h q 0 0 s) (R K h q 1 1 s)
    h q (original_actual_W_named_global_horizontal_match K h q 1 0 s)
    (original_actual_W_named_global_vertical_match K h q 1 0 s) hij

def originalActualWNamedHZeroCoefficientBoxMap (h q : ℕ) :
    letI := originalActualWNamedHZeroModule K h q
    Γ(M K h q,⊤) →ₗ[K] coefficientBox K h q := by
  let _ := originalActualWNamedHZeroModule K h q
  exact (R K h q 1 0).codRestrict (coefficientBox K h q) (original_actual_W_named_HZero_mem_coefficient_box K h q)

theorem original_actual_W_named_HZero_box_map_injective (h q : ℕ) :
    Function.Injective (originalActualWNamedHZeroCoefficientBoxMap K h q) := by
  intro s t he
  have hRead := congrArg (fun x : coefficientBox K h q => x.val) he
  change R K h q 1 0 s = R K h q 1 0 t at hRead
  exact original_actual_W_named_HZero_cell_coordinate_injective K h q (c 1 0) hRead

theorem original_actual_W_named_HZero_nonnegative_bound (h q : ℕ) :
    letI := originalActualWNamedHZeroModule K h q
    FiniteDimensional K Γ(M K h q,⊤) ∧ Module.finrank K Γ(M K h q,⊤)≤(h+1)*(q+1) := by
  let _ := originalActualWNamedHZeroModule K h q
  exact finite_dim_and_finrank_le_of_injective_chart K h q (R K h q 1 0)
    (original_actual_W_named_HZero_cell_coordinate_injective K h q (c 1 0))
    (fun s => (mem_coefficientBox_iff K _).mp (original_actual_W_named_HZero_mem_coefficient_box K h q s))

theorem original_actual_W_named_HZero_negative_eq_zero (h : ℤ) (q : ℕ) (hh : h<0)
    (s : Γ(M K h q,⊤)) : s=0 := by
  let _ := originalActualWNamedHZeroModule K h q
  apply original_actual_W_named_HZero_cell_coordinate_injective K h q (c 1 0)
  exact (horizontal_negative_twist_polynomial_eq_zero (R K h q 1 0 s) (R K h q 0 0 s) h hh
    (original_actual_W_named_global_horizontal_match K h q 1 0 s)).trans (map_zero _).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
