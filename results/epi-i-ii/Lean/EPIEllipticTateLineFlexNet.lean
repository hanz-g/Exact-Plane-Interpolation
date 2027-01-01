import EPIEllipticTateLineFlexSection

/-! The paired sections are obtained from the actual simple theta factor and two nonvanishing sections. They need no chosen Weierstrass equation. -/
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

include hq

theorem flex_sections {A : Submodule S (PowerSeries S)} (h : JetsEqual A (flexNet S q p 3)) :
    Nonempty (Flex A (flexNet S q p 3)) := by
  obtain ⟨u,h₀,k₀⟩ := whole_unit hq S (d:=3) (by decide) p ((-p⁻¹)^3)
  obtain ⟨b,h₂,k₂⟩ := whole_unit hq S (d:=2) (by decide) p ((-p⁻¹)^2)
  obtain ⟨a,h₁,k₁⟩ := simple_section hq S p
  have m := net_product hq S (d:=2) (e:=1) (by decide) (by decide) p
  have hv : b*a ∈ flexNet S q p 3 := m (Submodule.mul_mem_mul h₂ h₁)
  have hw : a*a*a ∈ flexNet S q p 3 :=
    m (Submodule.mul_mem_mul (net_product hq S (d:=1) (e:=1) (by decide) (by decide) p
      (Submodule.mul_mem_mul h₁ h₁)) h₁)
  obtain ⟨x,hx⟩ := h.right h₀
  obtain ⟨y,hy⟩ := h.right hv
  obtain ⟨z,hz⟩ := h.right hw
  exact ⟨⟨x,y,z,u,b*a,a*a*a,hx,hy,hz,order_zero.mpr k₀,(order_zero.mpr k₂).mul k₁,
    (k₁.mul k₁).mul k₁⟩⟩

end
end EPI.Elliptic.TateLine
