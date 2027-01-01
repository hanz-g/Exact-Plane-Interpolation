import EPI.ConicFactors

/-! Transport between any two odd configurations with the same three
directions. All target subspaces agree, including the critical one. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

variable {x y z : K}

variable {s : K} {j : ℕ}

variable {v : Diagram}

theorem scalar_multiple (f : R K) (Y : Submodule K (R K)) (hr : r ≠ 0) :
    multiple (C r*f) Y = multiple f Y := by
  ext g
  rw [mem_multiple,mem_multiple]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨r • w,Y.smul_mem r hw,by rw [smul_eq_C_mul];ring⟩
  · rintro ⟨w,hw,rfl⟩
    refine ⟨r⁻¹ • w,Y.smul_mem _ hw,?_⟩
    rw [smul_eq_C_mul,mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ hr,map_one,one_mul]

namespace Directions
variable (h : Directions v s x y z a b c d)

theorem symbol (h : Directions v s x y z a b c d) (k : v.core.even = false) (j : ℕ) :
    v.target a b c d j = if j < v.l then ⊥ else
      multiple (common v s x y z (j-v.l)) (forms K (v.rest (j-v.l))) := by
  simp only [Diagram.target,Diagram.part,Diagram.tailSpace,k,Bool.false_eq_true,
    and_false,↓reduceIte,h.fixed,scalar_multiple _ _ (h.weight_ne _)]

def motion {u : Cluster K} (orig : Directions u.v s x y z u.a u.b u.c u.d)
    (new : Directions u.v s x y z a b c d) (o : u.v.core.even = false) (g : General a b c d) :
    Cluster.Motion u where
  a := a
  b := b
  c := c
  d := d
  general := g
  fixed j := (new.symbol o j).trans (orig.symbol o j).symm

end Directions

end
end EPI.Quartet.Conic
