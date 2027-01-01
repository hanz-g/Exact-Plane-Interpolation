import EPIEllipticTateLineRemoveDeterminant

/-! A family of scalar numerators with the one-step reversal and regular determinant quotients yields a mirrored family of Laurent sequences. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

variable {n : ℕ} {x : ℤ} {r : Kˣ} {B : Fin (n+1) → Kˣ → K}


theorem after_division (hq : ‖(q : K)‖ < 1) (hp : cl q p ≠ 1) (h₂ : (2:K) ≠ 0)
    {N : ℤ} {m : Fin (n+1) → Kˣ} {H : Fin (n+1) → Kˣ → K}
    (f : ∀ i, Represents (sq_lt hq) (m i) d (B i))
    (e : ∀ i z, H i (q*z) = ↑(a*z^(-N-(i.val:ℤ))) * H i.rev z)
    (w : ∀ i z, H i z = det q p z^n * B i z) :
    ∃ A, (∀ i, Expansion (sq_lt hq) (m i) d (B i) (A i)) ∧
      Mirrored q (p^n/a) ((n:ℤ)-N) A := by
  choose A hA using fun i => (f i).expand
  obtain ⟨s,hs⟩ := det_away hq hp h₂
  refine ⟨A,hA,mirrored hq hA s (fun i z hz => ?_)⟩
  apply remove_det n a p z N i (hs z hz)
  rw [← w,← w,e]

end
end EPI.Elliptic.TateLine
