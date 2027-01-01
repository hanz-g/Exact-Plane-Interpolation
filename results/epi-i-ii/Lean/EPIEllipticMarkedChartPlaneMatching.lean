import EPIEllipticMarkedChartPlaneBranch

/-! Matching three homogeneous coordinates simultaneously requires only a smooth common fibre, transversality, and the exact plane equation on the two discs. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
local notation "Dₛ" => PowerSeries S
variable {A B u v : S} {x y z w : PowerSeries S}


variable {z' x' y' : PowerSeries S}

theorem PlaneBranch.compare (h : PlaneBranch A B u v z x y)
    (k : PlaneBranch A B u v z' x' y') (d : Regular A u v) :
    ∃ (σ : Dₛ ≃ₐ[S] Dₛ) (t : Dₛˣ),
      t.val * σ z = z' ∧ t.val * σ x = x' ∧ t.val * σ y = y' := by
  obtain ⟨p,q,b,i,a,c⟩ := h.normal
  obtain ⟨p',q',b',i',a',c'⟩ := k.normal
  obtain ⟨σ,v,w⟩ := b.matching b' i i' d
  obtain ⟨m,j⟩ := h.unit.map σ
  obtain ⟨n,l⟩ := k.unit
  let t := n*m⁻¹
  have e : t.val * σ z = z' := by simp [t,← j,← l,mul_assoc]
  exact ⟨σ,t,e,by rw [a,a',map_mul,v,mul_left_comm,e],
    by rw [c,c',map_mul,w,mul_left_comm,e]⟩

theorem compare_lines (σ : Dₛ ≃ₐ[S] Dₛ) (t : Dₛˣ)
    (l : t.val * σ z = z') (m : t.val * σ x = x') (n : t.val * σ y = y') (a b c : S) :
    t.val * σ (a • z + b • x + c • y) = a • z' + b • x' + c • y' := by
  simp only [PowerSeries.smul_eq_C_mul,map_add,map_mul,coeff_fixed,← l,← m,← n]
  ring

end
end EPI.Elliptic.MarkedChart
