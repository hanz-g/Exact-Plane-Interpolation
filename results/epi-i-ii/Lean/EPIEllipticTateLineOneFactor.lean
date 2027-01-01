import EPIEllipticTateLineGermProducts

/-! Separate one prescribed degree-one factor from a product system. Match a single value with a product and divide the difference. -/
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

theorem reindex_product (hd : 0 < d) (h : a*b = c) (f : Space q a d)
    (g : Space q b 2) (p u : Kˣ) :
    ∃ z : Space q c (d+2), taylor 2 p z.val = taylor 2 p f.val * taylor 2 p g.val ∧
      value hq (by omega) u z = value hq hd u f * value hq (by decide) u g := by
  subst c
  exact ⟨product f g,taylor_product (hq:=hq) hd (by decide) f g p 2,
    value_product hq hd (by decide) _ _ _⟩

theorem one_factor (hd : 2 ≤ d) (h : a*b = c * -u⁻¹) {x : P₀}
    (hx : x ∈ germs q p (a*b) (d+2)) :
    ∃ y ∈ germs q p a d * germs q p b 2, ∃ z ∈ germs q p c (d+1),
      x = y + z * taylor 2 p (single q (-u⁻¹)).val := by
  let _ := infinite_point hq
  rw [h] at hx
  obtain ⟨f,rfl⟩ := exists_germ hq (by omega) hx
  obtain ⟨g,v⟩ := nonvanishing hq b u (d:=2) (by decide)
  obtain ⟨l,w⟩ := evaluation_onto hq a u hd (value hq (by omega) u f / value hq (by decide) u g)
  obtain ⟨t,r,s⟩ := reindex_product hq (by omega) h l g p u
  have k : value hq (by omega) u (f-t) = 0 := by
    rw [map_sub,s,w,div_mul_cancel₀ _ v,sub_self]
  obtain ⟨z,e,_⟩ := (divide hq (d:=d+1) (by omega) c u (f-t)).mp k
  refine ⟨_,Submodule.mul_mem_mul (mem_germs hq (by omega) l p)
    (mem_germs hq (by decide) g p),_,mem_germs hq (by omega) z p,?_⟩
  have E : f = t + product z (single q (-u⁻¹)) := by rw [e,add_sub_cancel]
  rw [E,taylor_add (hq:=hq) (by omega),r,taylor_product (hq:=hq) (by omega) (by decide)]

end
end EPI.Elliptic.TateLine
