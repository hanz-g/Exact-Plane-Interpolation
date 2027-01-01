import EPI.BridgeSeam

/-! Derivative of a simple quotient factor. The velocities are normalized by the old denominator, so clearing the denominators gives exactly QuotientStep. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}
variable {x : Point K} {e : FieldOfDefinition →+* K} {a b : K}

variable {l : EPI.Incidence.value Marked.system x = 0} {o : Marked.Open x}

open Module

variable {u v : D K} {dx : Point K} {f g : D (Bin K)}

variable {t : Point (D K)}

variable {i j : Fin 11} {c y : K}

theorem factor_value (a c : K) (u : D K) (h : u.fst ≠ 0) :
    (valFiber a c u).fst = (quotient u.fst - c)*u.fst := by
  rw [valFiber,TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_add,show (2:D K).fst=(2:K) from rfl]
  change _ + _ - c*(u.fst+0) = _
  rw [add_zero,sub_mul,quotient_at h]

theorem at_root (a : K) (h : u.fst ≠ 0) (d : c = quotient u.fst) :
    valFiber a c u = eps (valFiber a c u).snd := by
  apply TrivSqZeroExt.ext
  · rw [factor_value _ _ _ h, d,sub_self,zero_mul];rfl
  rfl

def speed (a c : K) (u : D K) := (valFiber a c u).snd / u.fst

theorem speed_diff (l : QuotientStep u v a y) (b : u.fst ≠ 0) (h : v.fst ≠ 0)
    (i : c = quotient u.fst) (j : c = quotient v.fst) :
    speed a c u - speed a c v = y := by
  have z : (v+eps a) * valFiber a c u - (u+eps a) * valFiber a c v =
      (u+eps a)*(v+eps a)*eps y := by
    rw [← l.2.2,valFiber,valFiber]
    ring
  rw [at_root a b i,at_root a h j,scale_eps,scale_eps,scale_eps] at z
  have q := congrArg TrivSqZeroExt.snd z
  simp only [TrivSqZeroExt.snd_sub,eps,jet_snd,TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_add,jet_fst,add_zero] at q
  rw [speed,speed,div_sub_div _ _ b h,div_eq_iff (mul_ne_zero b h)]
  linear_combination q

def weight (x : Point K) (i : Fin 11) :=
  -(x 4 * ∏ j ∈ univ.erase i, (parameters x i - parameters x j))

theorem weight_ne (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0)
    (i : Fin 11) : weight x i ≠ 0 :=
  neg_ne_zero.mpr (mul_ne_zero o.top (prod_ne_zero_iff.mpr fun _ r =>
    sub_ne_zero.mpr (fun z => (mem_erase.mp r).1 (parameter_inj l o z).symm)))

end
end EPI.Incidence.Coble.Bridge
