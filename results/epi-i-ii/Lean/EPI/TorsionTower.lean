import EPI.TorsionDrop

/-! Restrictions of multiples of a fixed null class. In sufficiently high degree every positive multiple has the same linear dimension function. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
open Image EPIOneMarkedRees EPI.PolynomialJet MvPolynomial EPI.Leading
variable {K : Type*} [Field K] {f g r t : R K} {m n d : ℕ}
    {a b : Div} {v : Ten → K × K} {w : Fin 2 → K}

open EPIShared.ActualAtSitesMatrix

variable {k : ℕ}

abbrev tower (v : Ten → K × K) (f : R K) (a : Div) (k : ℕ) :=
  layer v f (k • a)

structure Stable (v : Ten → K × K) (f : R K) (a : Div) (k d : ℕ) : Prop where
  jets : Full v (twist (k • a) d)
  residual : Full v (twist ((k-1) • a) d)
  size : finrank K (tower v f a k d) = d*f.totalDegree

theorem eventually_full (v : Ten → K × K) (h : Function.Injective v) (a : Div) :
    ∃ c : ℕ, ∀ d : ℕ, c ≤ d → Full v (twist a d) := by
  obtain ⟨c,e⟩ := jet_bound h (ordersOf a)
  refine ⟨c+(-a.1).toNat,fun d l => ?_⟩
  have g : c ≤ (a.1 + d).toNat := by omega
  exact LinearMap.range_eq_top.mp (e _ g)

theorem eventually_stable (u : Actual v a f) (b : Null a) (h : Function.Injective v)
    (n : 0 < k) : ∃ c : ℕ, ∀ d : ℕ, c ≤ d → Stable v f a k d := by
  have g (i : Ten) : a.2 i ≤ (k • a).2 i := by
    rw [Prod.smul_snd,Pi.smul_apply,nsmul_eq_mul]
    nlinarith [u.positive i,show (1 : ℤ) ≤ k by omega]
  obtain ⟨l,hl,r⟩ := u.curve_high h g
  obtain ⟨m,s⟩ := eventually_full v h (k • a)
  obtain ⟨q,t⟩ := eventually_full v h ((k-1) • a)
  refine ⟨l.toNat+m+q,fun d w => ⟨s d (by omega),t d (by omega),?_⟩⟩
  have j : 0 ≤ (k • a).1 := by
    rw [Prod.smul_fst,nsmul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg _) b.degree.le
  have p := r (twist (k • a) d) rfl (by change l ≤ (k • a).1 + d;omega)
  have e : twist (k • a) d = k • a + d • plane := by
    ext <;> simp [twist,plane]
  have y : pair (twist (k • a) d) a = (d:ℤ) * f.totalDegree := by
    rw [e,pair_add,← natCast_zsmul a k,← natCast_zsmul plane d,pair_scale,pair_scale,
      ← norm,b.square,plane_pair,u.degree,mul_zero,zero_add]
  rw [y,b.square,b.orth,sub_zero,sub_zero,← Nat.cast_mul] at p
  exact_mod_cast (show (finrank K (W v f (twist (k • a) d)):ℤ) =
    (↑(d*f.totalDegree):ℤ) by omega)

theorem Stable.square (u : Stable v f a k d) (t : Stable v f a k (d+d)) :
    Square (tower v f a k) d := by
  unfold Square
  rw [u.size,t.size,add_mul,two_mul]

end
end EPI.Incidence.Coble.Torsion
