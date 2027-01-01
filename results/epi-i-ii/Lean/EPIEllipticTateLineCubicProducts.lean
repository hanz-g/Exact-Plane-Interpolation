import EPIPaperICommonGermElevenCoefficients

/-! Products of two complete cubic systems generate the sextic system. A single point division leaves the already established pencil product. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise
open ProductTest

include hq

theorem cut_cubic (p c : Kˣ) (h : c * -p⁻¹ = a) (f : Space q a 6)
    (k : value hq (by decide) p f = 0) :
    ∃ z ∈ germs q p c 5, taylor 2 p f.val = z * taylor 2 p (single q (-p⁻¹)).val := by
  subst a
  obtain ⟨z,e,_⟩ := (divide hq (d:=5) (by decide) c p f).mp k
  exact ⟨_,mem_germs hq (by decide) z p,by
    rw [← e]
    exact taylor_product (hq:=hq) (by decide) (by decide) z (single q (-p⁻¹)) p 2⟩

theorem cubics (a b p : Kˣ) :
    germs q p a 3 * germs q p b 3 = germs q p (a*b) 6 := by
  let _ := infinite_point hq
  refine le_antisymm (germ_product hq (d:=3) (e:=3) (by decide) (by decide) a b p) ?_
  intro x hx
  obtain ⟨f,rfl⟩ := exists_germ hq (by decide) hx
  obtain ⟨g,v⟩ := nonvanishing hq b p (d:=3) (by decide)
  obtain ⟨l,w⟩ := evaluation_onto hq a p (d:=3) (by decide)
    (value hq (by decide) p f / value hq (by decide) p g)
  have k : value hq (by decide) p (f - product l g) = 0 := by
    rw [map_sub,value_product hq (by decide) (by decide) l g p,w,div_mul_cancel₀ _ v,sub_self]
  obtain ⟨z,y,r⟩ := cut_cubic hq p (a*b / (-p⁻¹)) (div_mul_cancel _ _) _ k
  rw [mul_div_assoc,← pencil hq (d:=3) (by decide)] at y
  have t := Submodule.mul_mem_mul y (mem_germs hq (by decide) (single q (-p⁻¹)) p)
  rw [mul_assoc] at t
  have r₁ := germ_product hq (d:=2) (e:=1) (by decide) (by decide) (b / (-p⁻¹)) (-p⁻¹) p
  rw [div_mul_cancel] at r₁
  have e : f = (f - product l g) + product l g := (sub_add_cancel ..).symm
  rw [e,taylor_add (hq:=hq) (by decide),r,taylor_product (hq:=hq)
    (by decide) (by decide) l g p 2]
  exact Submodule.add_mem _ (mul_le_mul_right r₁ _ t)
    (Submodule.mul_mem_mul (mem_germs hq (by decide) l p) (mem_germs hq (by decide) g p))

end
end EPI.Elliptic.TateLine
