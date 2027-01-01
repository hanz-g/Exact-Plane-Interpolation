import EPIEllipticBinaryUniformScalarTests

/-! A product of marked expansions has the product multiplier. The statement uses actual convergent sections and works over any complete ultrametric field of characteristic zero. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
local notation "P₀" => PowerSeries K
open scoped Pointwise

include hq

theorem mem_germs (hd : 0 < d) (f : Space q c d) (p : Kˣ) :
    taylor 2 p f.val ∈ germs q p c d :=
  ⟨f.val,f.property,fun k => moment_sum (hq:=hq) hd f p 2 k⟩

theorem exists_germ (hd : 0 < d) {x : P₀} (hx : x ∈ germs q p c d) :
    ∃ f : Space q c d, taylor 2 p f.val = x := by
  obtain ⟨F,h⟩ := hx
  exact ⟨⟨F,h.1⟩,(h.realize hq hd).2⟩

theorem germ_product (hd : 0 < d) (he : 0 < e) (a b p : Kˣ) :
    germs q p a d * germs q p b e ≤ germs q p (a*b) (d+e) := by
  apply Submodule.mul_le.mpr
  intro x hx y hy
  obtain ⟨f,rfl⟩ := exists_germ hq hd hx
  obtain ⟨g,rfl⟩ := exists_germ hq he hy
  rw [← taylor_product (hq:=hq) hd he]
  exact mem_germs hq (by omega) _ _

end
end EPI.Elliptic.TateLine
