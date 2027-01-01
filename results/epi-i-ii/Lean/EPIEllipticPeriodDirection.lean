import EPIEllipticOldRestriction

/-! The normalized logarithm for unequal nodeWeights. All labelings have the same limit. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)

theorem scalar_ne (D : Coble.Div) (n : ℤ) (σ : Fin 9 → Fin 9) :
    scalar D n σ ≠ 0 := by
  exact mul_ne_zero (zpow_ne_zero _ w_ne)
    (prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (nodeWeight_ne i))

theorem log_scalar (D : Coble.Div) (n M : ℤ) (σ : Fin 9 → Fin 9)
    (v : AbsoluteValue Fld ℝ) :
    Real.log (v (scalar D n σ)) =
      (D.1+4*((numbers D).x:ℝ)-3*M-2*n) * Real.log (v w) +
        ∑ i, ((D.2 (σ i).succ:ℝ)-M) * Real.log (v (nodeWeight i)) := by
  have h (i : Fin 9) (_ : i ∈ univ) : v (nodeWeight i ^ (D.2 (σ i).succ-M)) ≠ 0 :=
    (v.pos_iff.mpr (zpow_ne_zero _ (nodeWeight_ne i))).ne'
  rw [scalar_formula D n M,map_mul,v.map_prod,
    Real.log_mul (v.pos_iff.mpr (zpow_ne_zero _ w_ne)).ne'
      (prod_ne_zero_iff.mpr h),Real.log_prod h]
  simp only [map_zpow₀,Real.log_zpow,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]

variable {ι : Type*} {l : Filter ι} {q : ι → Coble.Div} {m : ι → ℝ}
    {u : ℝ} {n : ι → ℤ}

theorem log_limit (h : Along l q m r (fun _ => 1))
    (b : Tendsto (fun i => n i / m i) l (𝓝 u))
    (σ : Fin 9 → Fin 9) (v : AbsoluteValue Fld ℝ) :
    Tendsto (fun i => Real.log (v (scalar (q i) (n i) σ)) / m i)
      l (𝓝 ((73-23*r-2*u)*Real.log (v w))) := by
  have t := (((h.deg.add (h.data.x.const_mul 4)).sub ((h.mark 0).const_mul 3)).sub
    (b.const_mul 2)).mul_const (Real.log (v w))
  have a := t.add (tendsto_finsetSum univ fun j _ =>
    ((h.mark (σ j).succ).sub (h.mark 0)).mul_const (Real.log (v (nodeWeight j))))
  simp only [sub_self,zero_mul,sum_const_zero,add_zero,X₀] at a
  rw [show 73-23*r-2*u = r+4*(19-6*r)-3*1-2*u by ring]
  refine a.congr fun i => ?_
  rw [log_scalar _ _ ((q i).2 0),add_div,Finset.sum_div]
  simp only [Function.comp_apply,← div_mul_eq_mul_div,sub_div,add_div]
  ring

end
end EPI.Elliptic
