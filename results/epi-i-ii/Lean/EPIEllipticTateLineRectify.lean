import EPIEllipticTateLineFlexNet

/-! A single flex chart at precision eleven rigidifies every system of degrees two to four that agrees to the same precision. -/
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

theorem rectify {A : Submodule S (PowerSeries S)} (h : JetsEqual A (flexNet S q p 3))
    (l : SeparatedAt (A*A*A)) :
    ∃ σ : PowerSeries S ≃ₐ[S] PowerSeries S,
      ∀ (W : Submodule S (PowerSeries S)) (d : ℕ) (c : Kˣ), 2 ≤ d → d ≤ 4 →
        SeparatedAt (A*A*W) → JetsEqual W (whole S q p c d) →
        ∃ t : (PowerSeries S)ˣ, ∀ x ∈ W, t.val * σ x ∈ whole S q p c d := by
  obtain ⟨f⟩ := flex_sections hq S h
  have y : flexNet S q p 3 * flexNet S q p 3 ≤ flexNet S q p 6 :=
    net_product hq S (by decide) (by decide) p
  have z : flexNet S q p 6 * flexNet S q p 3 ≤ flexNet S q p 9 :=
    net_product hq S (by decide) (by decide) p
  obtain ⟨σ,t,k⟩ := f.recover le_rfl y (whole_rank hq S (by decide) _ _) le_rfl z
    (whole_rank hq S (by decide) _ _) l
  exact ⟨σ,fun W _ c g j v w => k.propagate t.isUnit v (whole_complement hq S g j p c) w
    (whole_unit hq S g p c)⟩

end
end EPI.Elliptic.TateLine
