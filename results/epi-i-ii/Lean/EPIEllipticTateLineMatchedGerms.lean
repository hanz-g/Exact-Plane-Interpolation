import EPIEllipticTateLineTaylorSystem

/-! The single-period input keeps exactly the same Taylor series on the double period. The output germ is forced by its Laurent coefficients. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

open PowerSeries
local notation "P₀" => PowerSeries K

variable [CharZero K] {s : ℤ}

open Finset


theorem Expansion.germ {A : ℤ → K} (h : Expansion hq c d F A) (p : Kˣ) (s : ℤ) :
    (canonical hq p s).sys.has c d (F,taylor s p A) := by
  obtain ⟨hd,f,rfl,hf⟩ := h
  exact ⟨hd,f,hf,rfl⟩

theorem Expansion.read {A : ℤ → K} {T : P₀} (h : Expansion hq c d F A)
    (g : (canonical hq p s).sys.has c d (F,T)) : T = taylor s p A :=
  (canonical hq p s).unique g (h.germ p s)

theorem input_germ {A : ℤ → K} {i : ℕ} (h : Expansion hq (a⁻¹*p^i) d F A) (s : ℤ) :
    (canonical (sq_lt hq) p s).sys.has (inputWeight q p a d i) (2*d) (F,taylor s p A) := by
  have e : inputWeight q p a d i = (a⁻¹*p^i)^2*q^d := by
    rw [inputWeight,div_eq_mul_inv,inv_pow (p^2),inv_inv,← pow_mul p,
      mul_comm 2 i,pow_mul p,mul_right_comm,mul_pow]
  rw [e]
  obtain ⟨hd,f,rfl,hf⟩ := h
  exact ⟨by omega,twice f,hf,rfl⟩

omit [CharZero K] in
theorem Expansion.detect {A : ℤ → K} (h : Expansion hq c d F A) (w : F = 0) : A = 0 := by
  obtain ⟨hd,f,rfl,hf⟩ := h
  have e : f = 0 := unique hq hd ∅ (fun z _ => by rw [hf,w,map_zero];rfl)
  rw [e]
  rfl

end
end EPI.Elliptic.TateLine
