import BiranIIMulPlane

/-! Polynomial difference quotients in the second affine coordinate.
No field of rational functions or choice of polynomial normal form
is needed. -/
namespace BiranII
noncomputable section
variable {K : Type*} [Field K]

def horizontal (b : K) : K × K → K := fun p => p.2-b

theorem horizontal_finite (b : K) : finitePlane (horizontal b) := by
  have e : finitePlane (fun p : K × K => p.2) := by
    simpa using finite_monomial (1:K) 0 1
  exact finite_plane_sub e (finite_const b)

def splitsOff (b : K) (f : K × K → K) : Prop :=
  ∃ g : K × K → K, finitePlane g ∧ ∀ p, f p - f (p.1,b) = g p * horizontal b p

theorem monomial_split (b z : K) (i j : ℕ) :
    splitsOff b (fun p => z*p.1^i*p.2^j) := by
  induction j with
  | zero => exact ⟨0,finite_plane_zero,fun p => by simp⟩
  | succ j ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨(fun p : K × K => z*p.1^i*p.2^j) + g*(fun _ => b),
      finite_plane_add (finite_monomial _ _ _) (finite_plane_mul hg (finite_const _)),?_⟩
    intro p
    have h : z*p.1^i*p.2^j - z*p.1^i*b^j = g p * (p.2-b) := e p
    simp only [Pi.add_apply,Pi.mul_apply,horizontal,pow_succ]
    calc
      _ = z*p.1^i*p.2^j*(p.2-b) + (z*p.1^i*p.2^j - z*p.1^i*b^j)*b := by ring
      _ = _ := by rw [h]; ring

theorem sum_split (b : K) {ι : Type*} (s : Finset ι) (F : ι → K × K → K)
    (h : ∀ i, splitsOff b (F i)) : splitsOff b (∑ i ∈ s, F i) := by
  choose g hg e using h
  refine ⟨∑ i ∈ s, g i, finite_plane_sum _ _ (fun i _ => hg i),?_⟩
  intro p
  rw [Finset.sum_apply,Finset.sum_apply,Finset.sum_apply,← Finset.sum_sub_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => e i p

theorem horizontal_split (b : K) {f : K × K → K} (hf : finitePlane f) :
    splitsOff b f := by
  obtain ⟨d,c,rfl⟩ := hf
  have e : planeValue c = ∑ i : Fin d, ∑ j : Fin (i.val+1), fun p : K × K =>
      c i j * p.1^j.val * p.2^j.rev.val := by
    funext p
    simp only [Finset.sum_apply,planeValue,homValue]
  rw [e]
  exact sum_split _ _ _ fun i => sum_split _ _ _ fun j => monomial_split _ _ _ _

end
end BiranII
