import EPI.CobleHigh

/-! On a prime plane curve of root class the residual Hilbert function is one plus intersection once both jet spaces are in the interpolation range. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module
variable {f : R K}

theorem norm_sub (a b : Div) : norm (a-b) = norm a + norm b - 2*pair a b := by
  rw [sub_eq_add_neg,norm_add,norm_neg,neg_pair]
  ring

theorem k_sub (a b : Div) : Kdot (a-b) = Kdot a - Kdot b := by
  rw [sub_eq_add_neg,Kdot,pair_add,pair_neg,← sub_eq_add_neg]
  rfl

theorem Actual.restricted_high (u : Actual v a f) (r : Root a) (inj : Function.Injective v)
    {m : Ten → ℤ} (w : ∀ i, a.2 i ≤ m i) :
    ∃ N : ℤ, 0 ≤ N ∧ ∀ b : Div, b.2 = m → N ≤ b.1 →
      (finrank K (W v f b):ℤ) = pair b a + 1 := by
  obtain ⟨d,hd,s⟩ := exact_high inj m (fun i => (u.positive i).trans (w i))
  obtain ⟨e,he,t⟩ := exact_high inj (m-a.2) (fun i => sub_nonneg.mpr (w i))
  have k := u.effective.1
  refine ⟨d+e+a.1,by omega,?_⟩
  intro b y l
  have p := s b y (by omega)
  have q := t (b-a) (by rw [Prod.snd_sub,y]) (by rw [Prod.fst_sub];omega)
  rw [norm_sub,k_sub,r.orth,r.neg] at q
  have g := u.exact (b:=b) (by omega)
  omega

def plane : Div := (1,0)
theorem plane_pair (a : Div) : pair plane a = a.1 := by simp [pair,plane]

structure Window (v : Ten → K × K) (a z : Div) (f : R K) (b : Div) (n : ℕ) : Prop where
  degree : 3 ≤ b.1
  size : (n:ℤ) = pair b a
  dimension : finrank K (W v f b) = n+1
  twice : finrank K (W v f (b+b)) = 2*n+1
  shifted : finrank K (W v f (b+canonical)) = n+1
  sum : finrank K (W v f (b+canonical+z)) = n+(norm z).toNat+1
  lower : 0 < finrank K (W v f (b-plane))

end
end EPI.Incidence.Coble
