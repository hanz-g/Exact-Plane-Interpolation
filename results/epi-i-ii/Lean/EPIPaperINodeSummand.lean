import EPIPaperINodeIsolate

/-! Each transverse intersection point gives a canonical summand of the intersection ring even if other points of the chart are not simple. -/
namespace EPI.Incidence.Coble.SpecialNode
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image Bridge EPI.Leading
variable {K : Type*} [Field K] {m : ℕ} {z : Fin 2 → K} {S : Expansion K m}

open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.Splice
variable {f g : Bin K}

def IsFactor (ρ : SliceRing f g →+* K) (d : SliceRing f g) : Prop :=
  ρ d = 1 ∧ ∀ r, d * r = d * push f g (C (ρ r))

theorem factor_unique {ρ : SliceRing f g →+* K} (a b : SliceRing f g)
    (h : IsFactor ρ a) (l : IsFactor ρ b) : a = b := by
  have c := h.2 b
  have t := l.2 a
  rw [l.1,map_one,map_one,mul_one] at c
  rw [h.1,map_one,map_one,mul_one,mul_comm] at t
  exact c.symm.trans t

theorem split_off (h : NodeLocal.Contact z f g) :
    ∃ ρ : SliceRing f g →+* K,
      ρ.comp (push f g) = eval z ∧ ∃! d, IsFactor ρ d := by
  have e : pairIdeal f g ≤ RingHom.ker (eval z) := by
    rw [pairIdeal,Ideal.span_le]
    rintro _ (rfl|c)
    · exact h.on_base
    obtain rfl : _ = g := c
    exact h.on_lead
  let ρ := Ideal.Quotient.lift _ (eval z) e
  obtain ⟨d,n,a⟩ := separator h
  let u := C ((eval z d)⁻¹) * d
  have p : IsFactor ρ (push f g u) := by
    constructor
    · change eval z u = 1
      rw [show u = _ from rfl,map_mul,eval_C,inv_mul_cancel₀ n]
    intro r
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective r
    change push f g u * push f g w = push f g u * push f g (C (eval z w))
    rw [← map_mul,← map_mul,← sub_eq_zero,← map_sub,← mul_sub,SeamFlat.push,
      Ideal.Quotient.eq_zero_iff_mem]
    unfold u
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ (C ((eval z d)⁻¹)) (a w)
  exact ⟨ρ,rfl,push f g u,p,fun _ q => factor_unique _ _ q p⟩

end
end EPI.Incidence.Coble.SpecialNode
