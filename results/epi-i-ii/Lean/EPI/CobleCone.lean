import EPI.CoblePrime

/-! Lorentz inequalities for arbitrary ordered coefficient rings. Future projections are closed under addition and orthogonal to the canonical class. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
variable {a b : Div}

theorem lorentz {L : Type*} [CommRing L] [LinearOrder L] [IsStrictOrderedRing L]
    {d e : L} {x y : Ten → L} (p : 0 ≤ d) (q : 0 ≤ e)
    (h : ∑ i, (x i)^2 ≤ d^2) (g : ∑ i, (y i)^2 ≤ e^2) :
    ∑ i, x i * y i ≤ d*e := by
  apply le_of_sq_le_sq _ (mul_nonneg p q)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq univ x y).trans
    (mul_le_mul h g (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem Future.pairing (h : Future a) (g : Future b) : 0 ≤ pair a b := by
  apply sub_nonneg.mpr
  exact lorentz h.1.le g.1.le
    (sub_nonneg.mp ((norm_formula a) ▸ h.2)) (sub_nonneg.mp ((norm_formula b) ▸ g.2))

theorem Future.add (h : Future a) (g : Future b) : Future (a+b) := by
  refine ⟨add_pos h.1 g.1,?_⟩
  rw [norm_add]
  have := h.2
  have := g.2
  have := h.pairing g
  omega

theorem Cone.add (h : Cone a) (g : Cone b) : Cone (a+b) := by
  rcases h with rfl|h
  · rwa [zero_add]
  rcases g with rfl|g
  · exact Or.inr (by rwa [add_zero])
  exact Or.inr (h.add g)

theorem project_add (a b : Div) : projection (a+b) = projection a + projection b := by
  simp only [projection,Kdot,pair_add,add_smul]
  abel

@[simp] theorem project_zero : projection 0 = 0 := by
  simp [projection,Kdot,pair]

theorem project_multiple (n : ℕ) : projection (n • J) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,project_add,project_J,ih,add_zero]

def Admissible (a : Div) := (∃ n : ℕ, a = n • J) ∨ Future (projection a)

theorem Admissible.cone (h : Admissible a) : Cone (projection a) := by
  rcases h with ⟨n,rfl⟩|t
  · exact Or.inl (project_multiple n)
  exact Or.inr t

theorem Admissible.add (h : Admissible a) (t : Admissible b) : Admissible (a+b) := by
  rcases h with ⟨n,rfl⟩|h <;> rcases t with ⟨m,rfl⟩|t
  · exact Or.inl ⟨n+m,(add_smul _ _ _).symm⟩
  · exact Or.inr (by rwa [project_add,project_multiple,zero_add])
  · exact Or.inr (by rwa [project_add,project_multiple,add_zero])
  exact Or.inr (by rw [project_add];exact h.add t)

theorem Admissible.zero : Admissible 0 := Or.inl ⟨0,(zero_smul _ _).symm⟩

theorem Admissible.kernel (h : Admissible a) : projection a = 0 ↔ ∃ n : ℕ, a = n • J := by
  constructor
  · intro e
    apply h.resolve_right
    rw [e]
    exact fun g => (lt_irrefl (0:ℤ)) g.1
  rintro ⟨n,rfl⟩
  exact project_multiple n

end
end EPI.Incidence.Coble
