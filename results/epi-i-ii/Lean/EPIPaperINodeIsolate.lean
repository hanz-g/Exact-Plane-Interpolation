import EPIPaperINodeTag

/-! Divided differences give an explicit separator of one transverse crossing in the whole scheme-theoretic intersection. -/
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

theorem linearize (z : Fin 2 → K) (f : Bin K) :
    ∃ D : Fin 2 → Bin K, (∀ i, eval z (D i) = rowAt z f i) ∧
      f - C (eval z f) = D 0 * (X 0 - C (z 0)) + D 1 * (X 1 - C (z 1)) := by
  have a : eval z ∘ (C ∘ z) = z := by ext; simp
  have b : eval z ∘ X = z := by ext; simp
  obtain ⟨D,p,q⟩ := divided a b (MvPolynomial.map C f)
  have first : MvPolynomial.map (eval z) (MvPolynomial.map C f) = f := by
    rw [MvPolynomial.map_map,show (eval z).comp C = RingHom.id K from by ext;simp]
    exact MvPolynomial.map_id _
  rw [first] at p
  have last (r : Bin K) : eval X (MvPolynomial.map C r) = r ∧
      eval (C ∘ z) (MvPolynomial.map C r) = (C (eval z r) : Bin K) := by
    induction r using MvPolynomial.induction_on with
    | C => simp
    | add f g u w => simp [u,w]
    | mul_X f i u => simp [u]
  rw [(last f).1,(last f).2] at q
  exact ⟨D,p,q⟩

theorem separator (h : NodeLocal.Contact z f g) :
    ∃ d : Bin K, eval z d ≠ 0 ∧
      ∀ r : Bin K, d * (r - C (eval z r)) ∈ pairIdeal f g := by
  obtain ⟨D,a,v⟩ := linearize z f
  obtain ⟨E,b,w⟩ := linearize z g
  rw [h.on_base,map_zero,sub_zero] at v
  rw [h.on_lead,map_zero,sub_zero] at w
  refine ⟨detRows D E,by rw [detRows,map_sub,map_mul,map_mul,a,a,b,b]; exact h.trans,?_⟩
  have d (i : Fin 2) : detRows D E * (X i - C (z i)) ∈ pairIdeal f g := by
    apply Ideal.mem_span_pair.mpr
    fin_cases i
    · exact ⟨E 1,-D 1,by rw [v,w,detRows];ring!⟩
    exact ⟨-E 0,D 0,by rw [v,w,detRows];ring!⟩
  intro r
  obtain ⟨B,_,u⟩ := linearize z r
  rw [u,mul_add,mul_left_comm _ (B 0),mul_left_comm _ (B 1)]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (d 0)) (Ideal.mul_mem_left _ _ (d 1))

end
end EPI.Incidence.Coble.SpecialNode
