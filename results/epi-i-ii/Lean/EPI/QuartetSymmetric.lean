import EPI.QuartetSymbol

/-! The symmetric power is the multiplication image of the actual leading-conic subspace in the polynomial ring. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading

def W (a b c d : K × K) : Submodule K (R K) :=
  symbol (orders 1) (sites a b c d) 2

theorem symbol_mul (a b c d : K × K) (m n : ℕ) :
    symbol (orders m) (sites a b c d) (2*m) * symbol (orders n) (sites a b c d) (2*n) ≤
    symbol (orders (m+n)) (sites a b c d) (2*(m+n)) := by
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨u,du,hu,rfl⟩ := (mem_symbol ..).mp hx
  obtain ⟨v,dv,hv,rfl⟩ := (mem_symbol ..).mp hy
  rw [Nat.mul_add,mem_symbol]
  refine ⟨u*v,(totalDegree_mul ..).trans (Nat.add_le_add du dv),?_,top_mul du dv⟩
  intro i
  unfold orders at *
  rw [pow_add]
  exact Ideal.mul_mem_mul (hu i) (hv i)

theorem pow_W_le (a b c d : K × K) (m : ℕ) :
    W a b c d ^ m ≤ symbol (orders m) (sites a b c d) (2*m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    intro f hf
    obtain ⟨s,rfl⟩ := Submodule.mem_one.mp hf
    change C s ∈ symbol _ _ 0
    rw [mem_symbol]
    exact ⟨C s,by simp,by simp [orders],by simp [top]⟩
  | succ m ih =>
    rw [pow_succ]
    refine le_trans ?_ (symbol_mul a b c d m 1)
    exact Submodule.mul_le.mpr (fun _ h _ k => Submodule.mul_mem_mul (ih h) k)

theorem pencil_le_pow_W (a b c d : K × K) (m : ℕ) :
    pencil a b c d m ≤ W a b c d ^ m := by
  have hx : top 2 (P a b c d) ∈ W a b c d := by
    rw [W,mem_symbol]
    exact ⟨_,(totalDegree_mul ..).trans (Nat.add_le_add (degree_le ..) (degree_le ..)),
      fits_iff.mp (P_fits a b c d),rfl⟩
  have hy : top 2 (Q a b c d) ∈ W a b c d := by
    rw [W,mem_symbol]
    exact ⟨_,Q_le a b c d,fits_iff.mp (Q_fits a b c d),rfl⟩
  rintro _ ⟨s,rfl⟩
  simp only [binary,LinearMap.coe_mk,AddHom.coe_mk]
  apply Submodule.sum_mem
  intro i _
  have w := Submodule.mul_mem_mul ((W a b c d).pow_mem_pow hx i.val)
    ((W a b c d).pow_mem_pow hy (m-i.val))
  rw [← pow_add,show i.val+(m-i.val) = m from by omega] at w
  have z := (W a b c d ^ m).smul_mem (s i) w
  rw [Algebra.smul_def] at z
  exact z

theorem pencil_eq_pow (h : General a b c d) (m : ℕ) :
    pencil a b c d m = W a b c d ^ m := by
  apply le_antisymm (pencil_le_pow_W ..)
  rw [← leading h]
  exact pow_W_le ..

theorem W_rank (h : General a b c d) : finrank K (W a b c d) = 2 := by
  have e := pencil_rank h 1
  rwa [pencil_eq_pow h,pow_one] at e

theorem Diagram.symbol_even (v : Diagram) (h : General a b c d) (he : v.core.even = true) :
    symbol v.w (sites a b c d) v.l =
      multiple (v.G a b c d 0) (W a b c d ^ (v.core.h / 2)) := by
  rw [v.even_symbol h he,pencil_eq_pow h,Core.half]

end
end EPI.Quartet
