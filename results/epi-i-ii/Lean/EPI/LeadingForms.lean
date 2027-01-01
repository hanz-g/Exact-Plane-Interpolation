import EPI.LeadingSystem

/-! Dimensions of the actual binary forms and their multiples. No genericity hypothesis is imposed on the points. -/
namespace EPI.Leading
open EPIOneMarkedRees EPI.PolynomialJet BiranII
open MvPolynomial Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m n : ℕ} {f g : R K}

theorem empty_symbol (K : Type*) [Field K] (d : ℕ) :
    symbol (ι := Fin 0) (fun _ => 0) (fun _ => ((0,0) : K × K)) d = forms K d := by
  apply le_antisymm (symbol_le ..)
  intro g hg
  rw [mem_symbol]
  have h : g.IsHomogeneous d := hg
  refine ⟨g,?_,fun i => Fin.elim0 i,homogeneousComponent_eq_self h⟩
  by_cases a : g = 0
  · simp [a]
  · exact (h.totalDegree a).le

theorem empty_dim (K : Type*) [Field K] (k : ℕ) :
    planeDim (ι := Fin 0) (fun _ => 0) (fun _ => ((0,0) : K × K)) k = tri k := by
  apply le_antisymm
  · rw [← lower_dimension K]
    exact Submodule.finrank_le _
  · simpa [jetLength] using space_lower (ι := Fin 0) (fun _ => 0) (fun _ => ((0,0) : K × K)) k

theorem forms_finite (K : Type*) [Field K] (k : ℕ) : Module.Finite K (forms K k) := by
  rw [← empty_symbol]
  infer_instance

theorem forms_rank (K : Type*) [Field K] (k : ℕ) : finrank K (forms K k) = k+1 := by
  have h := graded (ι := Fin 0) (fun _ => 0) (fun _ => ((0,0) : K × K)) k
  rw [empty_symbol,empty_dim,empty_dim,tri_step] at h
  rw [add_comm _ (tri k),add_assoc (tri k)] at h
  exact Nat.add_left_cancel h

def multiple (f : R K) (V : Submodule K (R K)) : Submodule K (R K) :=
  V.map (LinearMap.mulLeft K f)

theorem mem_multiple (u : R K) (V : Submodule K (R K)) (g : R K) :
    g ∈ multiple u V ↔ ∃ z ∈ V, u * z = g := Iff.rfl

theorem multiple_rank (hf : f ≠ 0) (V : Submodule K (R K)) :
    finrank K (multiple f V) = finrank K V := by
  have h : Function.Injective (LinearMap.mulLeft K f) := fun _ _ e => mul_left_cancel₀ hf e
  exact (Submodule.equivMapOfInjective _ h V).finrank_eq.symm

variable {ι : Type*} [Fintype ι] {w : ι → ℕ} {p : ι → K × K} {k : ℕ}

theorem full (h : planeExact w p k) (h' : planeExact w p (k+1)) (hk : jetLength w ≤ tri k) :
    symbol w p k = forms K k := by
  let := forms_finite K k
  apply Submodule.eq_of_le_of_finrank_le (symbol_le ..)
  have z := graded w p k
  rw [h,h',tri_step] at z
  rw [forms_rank]
  omega

end
end EPI.Leading
