import BiranIIExtensionForm

/-! A degree above the allowed pole order is ruled out by
regularity at all points of one affine chart of the line at
infinity. -/
namespace BiranII
open Polynomial
noncomputable section
variable {K : Type*} [Field K] {d k : ℕ}

def projectiveRegular (k : ℕ) (f : K × K → K) : Prop :=
  ∀ τ : Bool, ∀ z : K, ∃ b h : K × K → K, finitePlane b ∧ finitePlane h ∧ h (z,0) ≠ 0 ∧
    ∀ u v : K, v ≠ 0 →
      v^k * f (v⁻¹ • chartDirection τ u) * h (u,v) = b (u,v)

theorem full_chart (f : K × K → K) (h : degreeAtMost k f) :
    projectiveRegular k f := by
  obtain ⟨c,rfl⟩ := h
  exact fun τ _ => ⟨_,fun _ => 1,extension_finite c τ,finite_const _,one_ne_zero,
    fun u v hv => by rw [mul_one,extension_transition c τ u v hv]⟩

theorem across_zero [Infinite K] (F G : K[X]) (e : ∀ x : K, x ≠ 0 → F.eval x = G.eval x) :
    F = G := by
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  apply Polynomial.funext
  intro x
  rw [eval_mul,eval_mul,eval_X]
  by_cases h : x = 0
  · rw [h,zero_mul,zero_mul]
  rw [e x h]

theorem missing_top [CharZero K] {c : Lower K (d+1)} (hk : k < d)
    (h : projectiveRegular k (planeValue c)) : c (Fin.last d) = 0 := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  apply detects_affine
  intro z
  obtain ⟨b,g,⟨i,B,rfl⟩,⟨j,G,rfl⟩,hg,e⟩ := h true z
  obtain ⟨m,E,hE⟩ := extension_finite c true
  let r := fun {a} (b : Lower K a) => planeLine (z,0) (0,1) b
  have he {a : ℕ} (b : Lower K a) (t : K) : (r b).eval t = planeValue b (z,t) := by
    unfold r
    rw [planeLine_eval]
    rw [show (z,(0:K))+t • ((0:K),1) = (z,t) from Prod.ext
      (by change z+t*0=z;ring) (by change 0+t*1=t;ring)]
  have eq : r E * r G = X^(d-k) * r B := by
    apply across_zero
    intro t ht
    rw [eval_mul,eval_mul,eval_pow,eval_X,he,he,he,hE,extension_transition c true z t ht,
      ← e z t ht]
    simp only [← mul_assoc,← pow_add,Nat.sub_add_cancel hk.le]
  have a := congrArg (eval (0:K)) eq
  rw [eval_mul,eval_mul,eval_pow,eval_X,zero_pow (Nat.sub_pos_of_lt hk).ne',zero_mul,
    he,he,hE,extension_top] at a
  exact (mul_eq_zero.mp a).resolve_right hg

end
end BiranII
