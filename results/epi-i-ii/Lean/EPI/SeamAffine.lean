import EPI.SeamDenominator

/-! The affine restriction to the normalization, with the chart denominator tracked explicitly. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

def scalar (K : Type*) [Field K] : K →+* Rat K := inc.comp C

def atNode (x : Point K) : R K →+* Rat K :=
  eval₂Hom (scalar K) (fun i => inc (V x i.succ) / inc (V x 0))

theorem atNode_C (x : Point K) (c : K) : atNode x (C c) = scalar K c :=
  eval₂Hom_C _ _ _

theorem atNode_X (x : Point K) (i : Fin 2) :
    atNode x (X i) = inc (V x i.succ) / inc (V x 0) :=
  eval₂Hom_X' _ _ _

theorem compare_affine (x : Point K) (F : H 3 K) :
    atNode x (affine F) =
      eval ![1,inc (V x 1) / inc (V x 0),inc (V x 2) / inc (V x 0)]
        (MvPolynomial.map (scalar K) F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [affine,aeval_C,MvPolynomial.algebraMap_eq,atNode_C,map_C,eval_C]
  | add f g l r => rw [map_add,map_add,l,r,map_add,map_add]
  | mul_X f i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul,map_X,eval_X,affine,aeval_X]
    congr 1
    fin_cases i
    · exact map_one (atNode x)
    · exact atNode_X x 0
    exact atNode_X x 1

theorem compare_pull (x : Point K) (F : H 3 K) :
    inc (pull x F) = eval (fun i => inc (V x i)) (MvPolynomial.map (scalar K) F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [pull,aeval_C,MvPolynomial.algebraMap_eq,map_C,eval_C];rfl
  | add f g l r => rw [map_add,map_add,l,r,map_add,map_add]
  | mul_X f i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul,map_X,eval_X,pull_X]

theorem affine_formula (x : Point K) (h : F.IsHomogeneous d) :
    inc (V x 0)^d * atNode x (affine F) = inc (pull x F) := by
  rw [compare_affine,compare_pull,← (h.map (scalar K)).eval_smul]
  congr 2
  funext i
  fin_cases i <;> simp [smul_eq_mul,mul_div_cancel₀ _ (inc_ne (chart_ne x))]

theorem along_pull (o : Marked.Open x) (h : F.IsHomogeneous d) :
    Along m (atNode x (affine F)) ↔ axis K ^ m ∣ pull x F := by
  rw [← along_inc,← affine_formula x h,← map_pow,along_mul (rel_chart o).pow_right]

end
end EPI.Incidence.Coble.Seam
