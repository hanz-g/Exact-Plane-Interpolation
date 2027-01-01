import EPI.TorsionCoefficients

/-! All coefficients used in a column comparison lie in a finite union of supports. No bound on the degree on the generic side is needed. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Matrix
variable {ι : Type} [Fintype ι] {x : ι → R K} {y : ι → R L}

abbrev Exponent := Fin 2 →₀ ℕ

def coefficientMatrix (x : ι → R K) (d : Finset Exponent) : Matrix d ι K :=
  Matrix.of fun i j => (x j).coeff i.val

theorem coefficient_apply (x : ι → R K) (d : Finset Exponent) (c : ι → K) (i : d) :
    (coefficientMatrix x d).mulVec c i = (∑ j, c j • x j).coeff i.val := by
  simp only [coefficientMatrix,mulVec,dotProduct,of_apply,MvPolynomial.coeff_sum,
    AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,smul_eq_mul]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem coeff_detect {d : Finset Exponent} (h : ∀ i, (x i).support ⊆ d) (e : f.support ⊆ d)
    {c : ι → K} (w : (coefficientMatrix x d).mulVec c = fun i => f.coeff i.val) :
    ∑ i, c i • x i = f := by
  ext1 j
  by_cases g : j ∈ d
  · exact (coefficient_apply x d c ⟨j,g⟩).symm.trans (congrFun w ⟨j,g⟩)
  have a (q : R K) (t : q.support ⊆ d) : q.coeff j = 0 := by
    by_contra v
    exact g (t (mem_support_iff.mpr v))
  rw [a f e,MvPolynomial.coeff_sum]
  exact sum_eq_zero fun i _ => by simp [a _ (h i)]

theorem coefficient_injective {d : Finset Exponent} (h : ∀ i, (x i).support ⊆ d)
    (j : LinearIndependent K x) : Function.Injective (coefficientMatrix x d).mulVec := by
  intro a b e
  have l : (coefficientMatrix x d).mulVec (a-b) = 0 := by rw [mulVec_sub,e,sub_self]
  have z := coeff_detect (f:=0) h (by simp) (c:=a-b) (by rw [l];rfl)
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp j _ z))

theorem polynomial_coordinates (l : ∀ i, Coeff p (x i) (y i))
    (j : LinearIndependent K x) (t : Coeff p f g)
    (c : ι → L) (e : ∑ i, c i • y i = g) :
    ∃ k : ι → K, ∑ i, k i • x i = f ∧ ∀ i, Related p (k i) (c i) := by
  classical
  let d := f.support ∪ univ.biUnion (fun i => (x i).support)
  have hx (i : ι) : (x i).support ⊆ d := fun _ b =>
    mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,b⟩)
  have hf : f.support ⊆ d := fun _ b => mem_union_left _ b
  have m : Entries p (coefficientMatrix x d) (coefficientMatrix y d) := fun _ i => l i _
  have w : (coefficientMatrix y d).mulVec c = fun i => g.coeff i.val := by
    funext i
    rw [coefficient_apply,e]
  obtain ⟨k,b,a⟩ := m.coordinates (coefficient_injective hx j)
    (x:=fun i => f.coeff i.val) (fun i => t i.val) c w
  exact ⟨k,coeff_detect hx hf b,a⟩

end
end EPI.Incidence.Coble.Torsion
