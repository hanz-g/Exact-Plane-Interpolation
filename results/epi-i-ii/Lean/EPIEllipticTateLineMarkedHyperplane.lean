import EPIEllipticMarkedChartCodimensionOne

/-! On the Tate cubic, a section vanishing at the marked argument lies in the pencil cut out by its degree-one block. This holds over the common field without choosing a topology on it. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise
open ProductTest MarkedChart
variable (S : Type*) [Field S] [Algebra K S]

include hq in
theorem marked_hyperplane (c p : Kˣ) :
    ∃ a ∈ whole S q p (-p⁻¹) 1, AtOrder 1 a ∧
      ∀ y ∈ whole S q p c 3, X ∣ y → ∃ v ∈ whole S q p (c/(-p⁻¹)) 2, y = a*v := by
  obtain ⟨a,k,g⟩ := simple_section hq S p
  rw [flexNet,pow_one] at k
  have t := whole_product hq S (d:=1) (e:=2) (by decide) (by decide) (-p⁻¹) (c/(-p⁻¹)) p
  rw [_root_.mul_comm (-p⁻¹),div_mul_cancel] at t
  exact ⟨a,k,g,fun _ hy => marked_kernel g (whole_rank hq S (by decide) _ _)
    (whole_rank hq S (by decide) _ _) (whole_unit hq S (by decide) p c)
    (fun x j => t (Submodule.mul_mem_mul k j)) hy⟩

end
end EPI.Elliptic.TateLine
