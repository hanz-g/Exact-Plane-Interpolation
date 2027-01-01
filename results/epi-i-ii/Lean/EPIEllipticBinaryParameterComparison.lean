import EPIEllipticBinaryParameterInjection

/-! The base parameter and the transverse frame may change simultaneously over the comparison field. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
open LinearMap Module
open scoped TensorProduct
variable {n : ℕ} {S : Type*} [Field S] [Algebra K S]
    {V : Type*} [AddCommGroup V] [Module K V] (e : PowerSeries S ≃ₐ[S] PowerSeries S)
open EPI.Incidence.Coble EPI.Mixed
open scoped LaurentSeries
variable {k : Type*} [Field k] [CharZero k] [Algebra (LaurentSeries k) S]
  {D : Div} {A : Powers} {z : ℚ} {o : ℕ} {l : ℕ → ℤ}


theorem parameter_comparison [FiniteDimensional K V] (τ : Torus k D)
    (b : Balanced n (n-2*(numbers D).x) l) (p : 0 < n) (q : 0 ≤ (z:ℝ)) (q₁ : (z:ℝ) ≤ 1/2)
    (F : V →ₗ[K] Rows K n) (u : ∀ x, FlatJet n (rows A.a z o) (fromTop (F x)))
    {d r : ℕ} (i : Function.Injective (readJet (fun _ => (d:ℤ)) F)) (h : d ≤ r)
    (j : A.a.toNat ≤ r)
    {a g : PowerSeries (PowerSeries S)} (w : LocalChange a g)
    (m : ∀ x, τ.MatchesTo S n r (pullFrame n a g (changeParameter e n (overRows S (F x))))) :
    finrank K V ≤ finrank (LaurentSeries k) (τ.space A z n o) := by
  have inst := τ.finite_checked S b p A z o
  refine le_trans ?_ (le_of_eq (τ.checked_rank S b p A z o))
  let R := readSteps (S:=S) n (fun _ => (r:ℤ))
  refine finite_lifts (S:=S) (U:=τ.checked S b p A z o) F ((R.comp (pullFrame n a g)).comp (changeParameter e n)) (parameter_detects e w (F:=F) (r:=r) i h)
    (R.comp (τ.observe S b p A z o)) ?_
  intro x
  obtain ⟨y,f⟩ := τ.lift_truncated S b p w A q q₁ o _ j (m x) ((change_flat e _ _).mpr (overRows_flat S (u x)))
  refine ⟨y,?_⟩
  funext c
  exact f c.1 c.2.val (by simpa only [EPI.Elliptic.len,Int.toNat_natCast] using c.2.isLt)

end
end EPI.Elliptic.Binary
