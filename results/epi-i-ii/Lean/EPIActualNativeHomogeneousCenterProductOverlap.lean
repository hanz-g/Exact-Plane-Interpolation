import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Equality
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.RingTheory.Ideal.Operations

/-! Finite lists of homogeneous degree-one center equations admit one
fixed common-degree product generating set. On the literal two-chart
overlap of the same projective space the normalized products differ
by one and the same unit, to the common degree. -/
namespace EPI.ActualNativeHomogeneousCenterProductOverlap
open HomogeneousLocalization MvPolynomial
open scoped Pointwise BigOperators
set_option autoImplicit false
noncomputable section
universe u w t

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w} (R : Type u) [CommRing R]
local notation "G" => (MvPolynomial.homogeneousSubmodule σ R)
local notation "P" => (MvPolynomial σ R)
local notation "H" b:arg => (Away G (MvPolynomial.X b))
local notation "O" b:arg c:arg => (Away G (MvPolynomial.X b * MvPolynomial.X c))

private theorem native_coord_mem (b : σ) : (MvPolynomial.X b : P) ∈ G 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R b)

def nativeCenterChartEval (b : σ) : P →ₐ[R] H b :=
  MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := R) b)

def nativeCenterOverlapLeft (b c : σ) : H b →+* O b c :=
  awayMap G (native_coord_mem R c) rfl

def nativeCenterOverlapRight (b c : σ) : H c →+* O b c :=
  awayMap G (native_coord_mem R b) (mul_comm (MvPolynomial.X b : P) (MvPolynomial.X c))

def nativeCenterOverlapUnit (b c : σ) : O b c :=
  nativeCenterOverlapRight R b c (TauCeti.MvPolynomial.awayXRatio (R := R) c b)

/-- A degree-one global form has precisely one common transition
factor in its normalized coordinates on the two actual standard opens. -/
theorem actual_native_center_linear_overlap (b c : σ) (f : P) (hf : f ∈ G 1) :
    nativeCenterOverlapRight R b c (nativeCenterChartEval R c f) =
      nativeCenterOverlapLeft R b c (nativeCenterChartEval R b f) *
        nativeCenterOverlapUnit R b c := by
  have h : f.IsHomogeneous 1 := (mem_homogeneousSubmodule _ _).mp hf
  unfold nativeCenterChartEval nativeCenterOverlapUnit nativeCenterOverlapLeft nativeCenterOverlapRight
  rw [h.aeval_awayXRatio c, h.aeval_awayXRatio b, TauCeti.MvPolynomial.awayXRatio_def]
  exact HomogeneousLocalization.awayMap_mk_one_eq_mul G (native_coord_mem R b)
    (native_coord_mem R c) (by simpa only [one_nsmul] using hf)

theorem actual_native_center_overlap_unit (b c : σ) :
    IsUnit (nativeCenterOverlapUnit R b c) := by
  let δ : O b c := nativeCenterOverlapLeft R b c (TauCeti.MvPolynomial.awayXRatio (R := R) b c)
  let γ : O b c := nativeCenterOverlapUnit R b c
  have h := actual_native_center_linear_overlap R b c (MvPolynomial.X c) (native_coord_mem R c)
  unfold nativeCenterChartEval at h
  simp only [MvPolynomial.aeval_X, TauCeti.MvPolynomial.awayXRatio_self, map_one] at h
  have hδ : δ * γ = 1 := h.symm
  exact ⟨⟨γ,δ,(mul_comm γ δ).trans hδ,hδ⟩,rfl⟩

/-- Fixed finite degree-one sets have finite common-degree product
generators, and they span exactly the product of the evaluated ideals
on each literal projective standard chart. -/
theorem actual_native_center_homogeneous_product_generators
    {ι : Type t} (s : Finset ι) (F : ι → Set P)
    (hFin : ∀ i, (F i).Finite) (hDeg : ∀ i, F i ⊆ G 1) (b : σ) :
    (∏ i ∈ s, F i).Finite ∧
      (∏ i ∈ s, F i) ⊆ G s.card ∧
      Ideal.span (nativeCenterChartEval R b '' (∏ i ∈ s, F i)) =
        ∏ i ∈ s, Ideal.span (nativeCenterChartEval R b '' F i) := by
  classical
  refine ⟨?_,?_,?_⟩
  · induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (Set.finite_one : (1 : Set P).Finite)
    | insert i s hi ih =>
        rw [Finset.prod_insert hi]
        exact (hFin i).mul ih
  · intro z hz
    obtain ⟨g,hg,hz'⟩ := (Set.mem_finsetProd s F z).mp hz
    rw [← hz']
    simpa using SetLike.prod_mem_graded G (fun _ : ι => (1 : ℕ)) g
      (fun i hi => hDeg i (hg hi))
  · rw [Set.image_finsetProd (nativeCenterChartEval R b), Ideal.prod_span]

/-- A finite product of the actual degree-one equations transforms
with the same unit to its common degree, independent of the choice
of one form from each center. -/
theorem actual_native_center_homogeneous_product_overlap
    {ι : Type t} (s : Finset ι) (F : ι → Set P)
    (hDeg : ∀ i, F i ⊆ G 1) (b c : σ) :
    IsUnit (nativeCenterOverlapUnit R b c) ∧
      ∀ z ∈ (∏ i ∈ s, F i),
        nativeCenterOverlapRight R b c (nativeCenterChartEval R c z) =
          nativeCenterOverlapLeft R b c (nativeCenterChartEval R b z) *
            (nativeCenterOverlapUnit R b c) ^ s.card := by
  refine ⟨actual_native_center_overlap_unit R b c,?_⟩
  intro z hz
  obtain ⟨g,hg,hz'⟩ := (Set.mem_finsetProd s F z).mp hz
  rw [← hz']
  simp only [map_prod]
  calc
    _ = ∏ i ∈ s, nativeCenterOverlapLeft R b c (nativeCenterChartEval R b (g i)) *
        nativeCenterOverlapUnit R b c :=
      Finset.prod_congr rfl (fun i hi =>
        actual_native_center_linear_overlap R b c (g i) (hDeg i (hg hi)))
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]

end
end EPI.ActualNativeHomogeneousCenterProductOverlap
