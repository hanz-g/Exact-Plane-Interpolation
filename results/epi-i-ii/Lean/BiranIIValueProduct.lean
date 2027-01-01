import BiranIIPlaneFunctions

/-! Products of represented functions are represented, directly
    from expansion into monomials. -/
namespace BiranII
open Module
noncomputable section
variable {K : Type*} [Field K]

theorem finite_plane_expand {d : ℕ} (c : Lower K d) (g : K × K → K)
    (h : ∀ z : K, ∀ a b : ℕ, finitePlane (fun p => z*p.1^a*p.2^b*g p)) :
    finitePlane (planeValue c * g) := by
  have e : planeValue c * g =
      ∑ i : Fin d, ∑ j : Fin (i.val+1), fun p : K × K =>
        c i j * p.1^j.val * p.2^j.rev.val * g p := by
    funext p
    simp only [Pi.mul_apply,Finset.sum_apply,planeValue,homValue,Finset.sum_mul]
  rw [e]
  exact finite_plane_sum _ _ (fun i _ => finite_plane_sum _ _ (fun j _ => h _ _ _))

theorem finite_plane_mul {f g : K × K → K} (hf : finitePlane f) (hg : finitePlane g) :
    finitePlane (f*g) := by
  obtain ⟨d,c,rfl⟩ := hf
  obtain ⟨e,b,rfl⟩ := hg
  refine finite_plane_expand c _ ?_
  intro z a t
  change finitePlane ((fun p : K × K => z*p.1^a*p.2^t) * planeValue b)
  rw [mul_comm]
  refine finite_plane_expand b _ ?_
  intro w i j
  convert finite_monomial (w*z) (i+a) (j+t) using 1
  funext p
  rw [pow_add,pow_add]
  ring

theorem finite_const (z : K) : finitePlane (fun _ : K × K => z) := by
  simpa using finite_monomial z 0 0

theorem finite_plane_sub {f g : K × K → K} (hf : finitePlane f) (hg : finitePlane g) :
    finitePlane (f-g) := by
  have h := finite_plane_add hf (finite_plane_mul (finite_const (-1)) hg)
  convert h using 1
  funext x
  simp [sub_eq_add_neg]

theorem finite_plane_pow {f : K × K → K} (hf : finitePlane f) (n : ℕ) :
    finitePlane (f^n) := by
  induction n with
  | zero => rw [pow_zero];exact finite_const _
  | succ n ih => rw [pow_succ];exact finite_plane_mul ih hf
end
end BiranII
