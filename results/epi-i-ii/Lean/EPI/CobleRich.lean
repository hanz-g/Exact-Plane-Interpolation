import EPI.CobleDensity

/-! The large residual system separates the chosen tangent direction. Multiplication by a nonzero lower-degree section supplies the linear coordinates. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module Image
variable {f : R K}

theorem linear_mem (i : Fin 2) (x : K) :
    (X i - C x : R K) ∈ sections v plane := by
  rw [mem_sections]
  constructor
  · rw [sub_eq_add_neg]
    apply (totalDegree_add _ _).trans
    simp [plane,totalDegree_X]
  intro j
  simp [ordersOf,plane]

theorem in_domain (h : Prime f) : IsDomain (Coord f) := by
  let : (ideal f).IsPrime := (Ideal.span_singleton_prime h.ne_zero).mpr h
  unfold Coord
  infer_instance

theorem rich [IsAlgClosed K] (h : Prime f) (d : 1 ≤ b.1)
    (l : 0 < finrank K (W v f (b-plane))) : Rich (W v f b) := by
  let := in_domain h
  obtain ⟨x,m,t⟩ := (Submodule.ne_bot_iff _).mp (mt Submodule.finrank_eq_zero.mpr l.ne')
  intro y e
  obtain ⟨P,u,n⟩ := closed h (mul_ne_zero t e)
  rw [map_mul,mul_ne_zero_iff] at n
  obtain ⟨w,q,z⟩ := tangent f P
  obtain ⟨i,j⟩ := Function.ne_iff.mp q
  let p := onPoint P u
  let δ := onPoint _ (at_tangent P w u z)
  let g : R K := X i - C (P i)
  have a : res f g ∈ W v f plane := mem_W.mpr ⟨g,linear_mem _ _,rfl⟩
  have o : p (res f g) = 0 := by
    change aeval P (X i - C (P i)) = 0
    simp
  have k : (δ (res f g)).snd = w i := by
    rw [show δ (res f g) = aeval (vary P w) g from rfl,aeval_jet,jet_snd]
    unfold g
    rw [diff_sub,diff_x]
    simp [diff]
  refine ⟨p,n.2,δ,fst_onPoint P w u z,x*res f g,?_,by rw [map_mul,o,mul_zero],?_⟩
  · simpa only [sub_add_cancel] using restriction_mul
      (show 0 ≤ (b-plane).1 from sub_nonneg.mpr d) (show 0 ≤ plane.1 by decide) m a
  rw [deriv_product p δ (fst_onPoint P w u z),o,zero_mul,add_zero,k]
  exact mul_ne_zero n.1 j

end
end EPI.Incidence.Coble
