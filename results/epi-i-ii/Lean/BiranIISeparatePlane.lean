import BiranIIVanPoly

/-! Separate distinct affine points and make one-point CRT masks. -/
namespace BiranII
noncomputable section
variable {K ι : Type*} [Field K]

theorem finite_separator {p q : K × K} (h : p ≠ q) :
    ∃ f : K × K → K, finitePlane f ∧ f p = 1 ∧ f q = 0 := by
  have helper (u : K × K → K) (h₁ : finitePlane u) (h₂ : u p ≠ u q) :
      ∃ f : K × K → K, finitePlane f ∧ f p = 1 ∧ f q = 0 := by
    refine ⟨(u - fun _ => u q) * fun _ => (u p-u q)⁻¹,
      finite_plane_mul (finite_plane_sub h₁ (finite_const _)) (finite_const _),?_,?_⟩
    · exact mul_inv_cancel₀ (sub_ne_zero.mpr h₂)
    · simp
  by_cases hf : p.1 = q.1
  · refine helper Prod.snd ?_ (fun hs => h (Prod.ext hf hs))
    simpa using finite_monomial (1:K) 0 1
  · refine helper Prod.fst ?_ hf
    simpa using finite_monomial (1:K) 1 0

theorem finite_mask (n : ι → ℕ) (p : ι → K × K) (hp : Function.Injective p)
    (i : ι) (s : Finset ι) (hi : i ∉ s) :
    ∃ g : K × K → K, finitePlane g ∧ vanishes (n i) (p i) (1-g) ∧
      ∀ j ∈ s, vanishes (n j) (p j) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,finite_const _,?_,fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    rw [sub_self]
    exact vanishes_zero _ _
  | @insert j s hj ih =>
    obtain ⟨ij,hi'⟩ := not_or.mp (mt Finset.mem_insert.mpr hi)
    obtain ⟨u,hu,hui,hus⟩ := ih hi'
    obtain ⟨f,hf,hfi,hfj⟩ := finite_separator (hp.ne ij)
    obtain ⟨v,hv,hvi,hvj⟩ := vanishes_delta f hf hfi hfj (n i) (n j)
    refine ⟨u*v,finite_plane_mul hu hv,?_,?_⟩
    · rw [show (1:K × K → K)-u*v = (1-u)*v+(1-v) by ring]
      exact vanishes_add (vanishes_left hui hv) hvi
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hs
      · rw [mul_comm]
        exact vanishes_left hvj hu
      · exact vanishes_left (hus l hs) hv
end
end BiranII
