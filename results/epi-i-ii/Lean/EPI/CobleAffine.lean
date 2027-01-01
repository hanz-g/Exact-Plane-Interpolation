import EPI.CobleLocal

/-! Dehomogenizing at X=1 preserves the degree bound and restricts the partials to the two affine directions. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {p : K × K} {f g : R K} {m n : ℕ}

open Image
variable {F : H 3 K} {x : Point K}

def affine : H 3 K →ₐ[K] H 2 K := aeval ![1,X 0,X 1]

def planePoint (p : K × K) : Fin 3 → K := ![1,p.1,p.2]

theorem affine_degree (h : F.IsHomogeneous n) : (affine F).totalDegree ≤ n := by
  have l (i : Fin 3) : (![1,(MvPolynomial.X 0 : H 2 K),MvPolynomial.X 1] i : H 2 K).totalDegree ≤ 1 := by
    fin_cases i <;> simp
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add f g _ _ u v =>
    rw [map_add]
    exact (totalDegree_add _ _).trans (max_le u v)
  | monomial d r hr =>
    rw [affine,aeval_monomial,MvPolynomial.algebraMap_eq]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add,Finsupp.prod]
    apply (totalDegree_finsetProd _ _).trans
    have t : d.degree = n := by rw [Finsupp.degree_eq_weight_one];exact hr
    rw [← t]
    apply sum_le_sum
    intro i _
    apply (totalDegree_pow _ _).trans
    exact (Nat.mul_le_mul_left _ (l i)).trans (le_of_eq (mul_one _))

theorem affine_jet (p : K × K) (F : H 3 K) (i : Fin 2) :
    aeval (vary (markCoordinate p) (Pi.single i 1)) (affine F) =
      aeval (vary (planePoint p) (Pi.single i.succ 1)) F := by
  let u := vary (markCoordinate p) (Pi.single i 1)
  suffices (aeval (R:=K) u).comp affine =
    aeval (vary (planePoint p) (Pi.single i.succ 1)) from DFunLike.congr_fun this F
  apply MvPolynomial.algHom_ext
  intro j
  rw [AlgHom.comp_apply,affine,aeval_X,aeval_X]
  fin_cases i <;> fin_cases j <;>
    simp [u,vary,markCoordinate,planePoint] <;> rfl

theorem affine_value (p : K × K) (F : H 3 K) :
    eval (markCoordinate p) (affine F) = eval (planePoint p) F := by
  have h := affine_jet p F 0
  rw [aeval_jet,aeval_jet] at h
  exact congrArg TrivSqZeroExt.fst h

theorem affine_partial (p : K × K) (F : H 3 K) (i : Fin 2) :
    eval (markCoordinate p) (pderiv i (affine F)) = eval (planePoint p) (pderiv i.succ F) := by
  have h := affine_jet p F i
  rw [aeval_jet,aeval_jet,diff_at_basis,diff_at_basis] at h
  exact congrArg TrivSqZeroExt.snd h

end
end EPI.Incidence.Coble
