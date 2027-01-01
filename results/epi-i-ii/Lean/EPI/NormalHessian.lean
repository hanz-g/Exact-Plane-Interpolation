import EPI.NormalPolar

/-! The linear map taking a velocity to the gradient of the first variation is bijective. It therefore realizes any prescribed correction of the gradient, with a unique velocity. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

open Module
variable {e : FieldOfDefinition →+* K} {d m n : ℕ} {a : Div}

variable {i : Fin 9} {j : Ten} {b : Branch} {Q U : H 2 K}

variable {P : K × K} {U W : Fin 2 → K}

def directional (f : R K) : Vec K →ₗ[K] R K where
  toFun w := direction w f
  map_add' u v := by simp [direction,add_mul,sum_add_distrib]
  map_smul' c u := by
    simp [direction,smul_eq_C_mul,mul_assoc]

def hessian (P : K × K) (f : R K) : Vec K →ₗ[K] Dual K (Vec K) where
  toFun w := Image.diff (markCoordinate P) (directional f w)
  map_add' u v := by apply LinearMap.ext;intro z;rw [map_add,diff_add,LinearMap.add_apply]
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    rw [map_smul,LinearMap.smul_apply,smul_eq_C_mul,diff_mul]
    simp [Image.diff]

theorem SplitPolar.separate (t : SplitPolar P f)
    (h : ∀ w, polar (markCoordinate P) U w f = 0) : U = 0 := by
  obtain ⟨A,B,r,n,v,e⟩ := t
  have d : finrank K (Vec K) = finrank K (K × K) := by
    unfold Vec
    rw [finrank_pi,Fintype.card_fin,finrank_prod,finrank_self]
  have j := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mpr
    (show Function.Surjective (A.prod B) from v)
  obtain ⟨x,c⟩ := v (0,1)
  obtain ⟨y,b⟩ := v (1,0)
  have l := h x
  have m := h y
  rw [e,show A x = 0 from congrArg Prod.fst c,show B x = 1 from congrArg Prod.snd c,
    mul_one,zero_mul,add_zero] at l
  rw [e,show A y = 1 from congrArg Prod.fst b,show B y = 0 from congrArg Prod.snd b,
    mul_zero,one_mul,zero_add] at m
  apply j
  rw [map_zero]
  exact Prod.ext ((mul_eq_zero.mp l).resolve_left n) ((mul_eq_zero.mp m).resolve_left n)

theorem SplitPolar.nonsingular (t : SplitPolar P f) : Function.Bijective (hessian P f) := by
  have d : finrank K (Vec K) = finrank K (Dual K (Vec K)) := by
    change _ = finrank K (Vec K →ₗ[K] K)
    rw [finrank_linearMap,finrank_self,mul_one]
  have h : Function.Injective (hessian P f) := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    exact fun u r => t.separate fun v => DFunLike.congr_fun r v
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp h⟩

end
end EPI.Incidence.Coble.Normal
