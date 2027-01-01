import EPIEllipticTateLineOneFactor

/-! The degree-two theta pencil multiplies onto the full system from degree three on. Two independent one-point divisions also handle a repeated zero in the chosen factorization. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise

include hq

theorem pencil_step (h : 2 ≤ d) (a b p : Kˣ) :
    germs q p a (d+1) * germs q p b 2 = germs q p (a*b) (d+1+2) := by
  refine le_antisymm (germ_product hq (by omega) (by decide) a b p) ?_
  intro x hx
  have one : -(-1:Kˣ)⁻¹ = 1 := by simp
  have last : -(-b⁻¹)⁻¹ = b := by simp
  obtain ⟨y,v,z,w,rfl⟩ := one_factor hq (by omega : 2 ≤ d+1)
    (c:=a*b) (u:=-1) (by rw [one,mul_one]) hx
  obtain ⟨l,r,t,s,rfl⟩ := one_factor hq h (c:=a) (u:=-b⁻¹) (by rw [last]) w
  rw [add_mul,mul_assoc t]
  refine Submodule.add_mem _ v (Submodule.add_mem _ ?_ ?_)
  · have j := Submodule.mul_mem_mul r (mem_germs hq (by decide) (single q (-(-1)⁻¹)) p)
    rw [one,mul_right_comm] at j
    have k := germ_product hq (by omega : 0 < d) (by decide : 0 < 1) a 1 p
    rw [mul_one] at k
    rw [one]
    exact (mul_le_mul_left k (germs q p b 2)) j
  · apply Submodule.mul_mem_mul s
    have j := germ_product hq (by decide : 0 < 1) (by decide : 0 < 1) (-(-b⁻¹)⁻¹) (-(-1)⁻¹) p
      (Submodule.mul_mem_mul (mem_germs hq (by decide) (single q (-(-b⁻¹)⁻¹)) p)
        (mem_germs hq (by decide) (single q (-(-1)⁻¹)) p))
    rw [one,last]
    rwa [one,last,mul_one] at j

theorem pencil (h : 3 ≤ d) (a b p : Kˣ) :
    germs q p a d * germs q p b 2 = germs q p (a*b) (d+2) := by
  obtain ⟨i,hi⟩ : ∃ i, d = i + 1 := ⟨d-1,by omega⟩
  subst d
  exact pencil_step hq (by omega) a b p

end
end EPI.Elliptic.TateLine
