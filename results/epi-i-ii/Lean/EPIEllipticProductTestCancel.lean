import EPIEllipticProductTestCross

/-! Cancel a pencil by a two-term rank calculation. If multiplication raises the dimension twice by two, the preceding space is characterized by the single next space. -/
namespace EPI.Elliptic.ProductTest
noncomputable section
set_option autoImplicit false
open LinearMap Module
open scoped Pointwise
variable {S R : Type*} [Field S] [CommRing R] [Algebra S R]
  {U V P W : Submodule S R} {a b : R} {d : ℕ}

theorem cross_exact (p : P * U ≤ V) (h : a ∈ P) (k : b ∈ P)
    (e : P = Submodule.span S {a,b}) (ha : IsUnit a)
    (u : finrank S U = d) (v : finrank S V = d+2) (j : d+4 ≤ finrank S (P*V)) :
    LinearMap.range (syzygy p h k) = LinearMap.ker (cross V a b) := by
  let _ : Module.Finite S V := Module.finite_of_finrank_pos (by omega)
  apply Submodule.eq_of_le_of_finrank_le (syzygy_cross p h k)
  rw [LinearMap.finrank_range_of_inj (syzygy_injective p h k ha)]
  have m := Submodule.finrank_mono (cross_range e V)
  have z := (cross V a b).finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at z
  omega

theorem cancel (p : P * U ≤ V) (e : P = Submodule.span S {a,b}) (ha : IsUnit a)
    (u : finrank S U = d) (v : finrank S V = d+2) (j : d+4 ≤ finrank S (P*V))
    (f : P * W ≤ V) : W ≤ U := by
  have h : a ∈ P := by rw [e];exact Submodule.subset_span (by simp)
  have k : b ∈ P := by rw [e];exact Submodule.subset_span (by simp)
  intro x hx
  have g := syzygy_cross f h k (LinearMap.mem_range_self _ (⟨x,hx⟩ : W))
  rw [← cross_exact p h k e ha u v j] at g
  obtain ⟨y,t⟩ := g
  have z : -(a*(y:R)) = -(a*x) := congrArg (fun z : V × V => (z.2 : R)) t
  exact (ha.mul_right_inj.mp (neg_injective z)) ▸ y.property

end
end EPI.Elliptic.ProductTest
