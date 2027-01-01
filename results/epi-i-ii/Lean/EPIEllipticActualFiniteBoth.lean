import EPIEllipticActualFinitePeriodNonresonance
import EPIEllipticFiniteNonresonanceDeterminant

/-! The original finite §10.1 arithmetic Clean alternative implies BOTH
concrete old marked limiting determinants. The lower and higher profiles
are exactly Tests.squares and both choices of every square-root sign
are retained. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Mixed
open scoped Classical

theorem actual_equal_Both_of_clean
    {d m a : ℤ} {n : ℕ} {z : ℝ}
    (g : Tests a (numbers ((d,fun _ => m):Div)).x n z)
    (hJ : 3 ≤ EPI.Tail.linearJ d m (n:ℤ))
    (hJ' : 3 ≤ EPI.Tail.linearJ d m ((n+1:ℕ):ℤ))
    (hc : EPI.Period.Clean Marked.w d m ((n+1:ℕ):ℤ)) :
    Both ((d,fun _ => m):Div) a n z := by
  have c := (actual_model_clean_iff d m ((n+1:ℕ):ℤ)).mpr hc
  have c₀ := c (n:ℤ) (Or.inl (by omega))
  have c₁ := c ((n+1:ℕ):ℤ) (Or.inr rfl)
  intro σ A B X hA hB hX
  have hB' : B^2 = scalar ((d,fun _ => m):Div) ((n+1:ℕ):ℤ) σ ^2 := by
    simpa only [Nat.cast_add,Nat.cast_one] using hB
  obtain ⟨u,u₀,u₁,v⟩ := actual_model_period_nonresonant σ hJ c₀ hA hX
  obtain ⟨u',u₀',u₁',v'⟩ := actual_model_period_nonresonant σ hJ' c₁ hB' hX
  have p := g.squares
  exact ⟨actual_limiting_det_finite p.small (by omega) u u₀ u₁ v,
    actual_limiting_det_finite p.large (by omega) u' u₀' u₁' v'⟩

theorem actual_equal_Both_of_span
    {d m a : ℤ} {n : ℕ} {z : ℝ}
    (g : Tests a (numbers ((d,fun _ => m):Div)).x n z)
    (h : EPI.Tail.Span d m ((n+1:ℕ):ℤ))
    (hc : EPI.Period.Clean Marked.w d m ((n+1:ℕ):ℤ)) :
    Both ((d,fun _ => m):Div) a n z :=
  actual_equal_Both_of_clean g (h n (Or.inl (by omega))).1
    (h ((n+1:ℕ):ℤ) (Or.inr rfl)).1 hc

theorem actual_equal_Both_of_short_span
    {d m a : ℤ} {n : ℕ} {z : ℝ}
    (g : Tests a (numbers ((d,fun _ => m):Div)).x n z)
    (h : EPI.Tail.ShortSpan d m ((n+1:ℕ):ℤ)) :
    Both ((d,fun _ => m):Div) a n z :=
  actual_equal_Both_of_clean g (h n (Or.inl (by omega))).1
    (h ((n+1:ℕ):ℤ) (Or.inr rfl)).1
    (Marked.place.short h)

end
end EPI.Elliptic
