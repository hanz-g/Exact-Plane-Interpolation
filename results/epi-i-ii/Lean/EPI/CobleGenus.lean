import EPI.CobleProduct

/-! The residual Hilbert function and adjunction lower bound for a plane prime, using only jet interpolation and the product inequality. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module
variable {f j : R K} {z : Div} {n : ℕ}

theorem Actual.curve_high (u : Actual v a f) (inj : Function.Injective v)
    {m : Ten → ℤ} (w : ∀ i, a.2 i ≤ m i) :
    ∃ N : ℤ, 0 ≤ N ∧ ∀ b : Div, b.2 = m → N ≤ b.1 →
      2 * (finrank K (W v f b):ℤ) = 2 * pair b a - norm a - Kdot a := by
  obtain ⟨d,hd,s⟩ := exact_high inj m (fun i => (u.positive i).trans (w i))
  obtain ⟨e,he,t⟩ := exact_high inj (m-a.2) (fun i => sub_nonneg.mpr (w i))
  have k := u.effective.1
  refine ⟨d+e+a.1,by omega,?_⟩
  intro b y l
  have p := s b y (by omega)
  have q := t (b-a) (by rw [Prod.snd_sub,y]) (by rw [Prod.fst_sub];omega)
  rw [norm_sub,k_sub] at q
  have g := u.exact (b:=b) (by omega)
  omega

theorem curve_square_size [IsAlgClosed K] (v : Ten → K × K) (h : Prime f) (d : 0 ≤ b.1) :
    2 * finrank K (W v f b) ≤ finrank K (W v f (b+b)) + 1 := by
  let := in_domain h
  refine square_size ?_ fun _ x _ y => restriction_mul d d x y
  intro x t
  obtain ⟨P,u,n⟩ := closed h t
  exact ⟨onPoint P u,n⟩

theorem Actual.adjunction [IsAlgClosed K] (u : Actual v a f) (h : Prime f)
    (inj : Function.Injective v) : -2 ≤ norm a + Kdot a := by
  obtain ⟨n,hn,s⟩ := u.curve_high inj (m:=a.2) (fun _ => le_rfl)
  have w (i : Ten) : a.2 i ≤ (a.2+a.2) i := le_add_of_nonneg_right (u.positive i)
  obtain ⟨m,hm,t⟩ := u.curve_high inj w
  let b : Div := (n+m,a.2)
  have x := s b rfl (by change n ≤ n+m; omega)
  have y := t (b+b) rfl (by change m ≤ n+m+(n+m); omega)
  rw [pair_add] at y
  have z := curve_square_size v h (b:=b) (by change 0 ≤ n+m; omega)
  omega

end
end EPI.Incidence.Coble
