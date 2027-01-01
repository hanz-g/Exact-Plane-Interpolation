import EPI.ImageOmitPair

/-! Values and linear terms of quartics lifting a multiple of the conductor. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module
variable {K : Type*} [Field K] {x : Point K} {F : H 3 K} {P : Fin 3 → K}

variable [CharZero K]

theorem lift_branch (o : Marked.Open x) (s : value Marked.system x = 0)
    (n : Node) {u : H 2 K} (h : u.IsHomogeneous 4) :
    ∃ f : H 3 K, f.IsHomogeneous 4 ∧ pull x f = conductor x * u ∧
      eval (mark x n) f = 0 ∧
      ∀ b, diff (mark x n) f (velocity x (n,b)) = 0 ↔ eval (branch x (n,b)) u = 0 := by
  have z (i : Branch) : eval (branch x i) (conductor x * u) = 0 := by
    rw [map_mul,conductor_at,zero_mul]
  obtain ⟨f,e,w⟩ := lift_quartic o s ((conductor_hom x).mul h) z
  refine ⟨f,e,w,by rw [mark,← pull_at,w,z],?_⟩
  have t (b : Bool) :
      diff (atPair x (branch x (n,b))) f (velocity x (n,b)) = 0 ↔
      eval (branch x (n,b)) u = 0 := by
    rw [velocity,← follows,w,diff_mul,conductor_at,zero_mul,zero_add,mul_eq_zero]
    exact or_iff_left (conductor_simple o _)
  intro b
  cases b
  · exact t false
  rw [mark,paired o s,diff_scale _ _ _ e,mul_eq_zero,
    or_iff_right (pow_ne_zero _ (ratio_ne o _)),t]

theorem lift_nonzero (o : Marked.Open x) (s : value Marked.system x = 0)
    (n : Node) {h : H 2 K} (a : h.IsHomogeneous 1)
    (b : ∀ i, eval (branch x (n,i)) h = 1) :
    ∃ l : H 2 K, l.IsHomogeneous 1 ∧ ∃ c : H 3 K,
      c.IsHomogeneous 4 ∧ pull x c = remainder x n * h^5 * l ∧
      eval (mark x n) c ≠ 0 := by
  obtain ⟨l,lh,f,g⟩ := pair_linear o n
    (ratio x n ^ 4 / eval (branch x (n,false)) (remainder x n))
    (1 / eval (branch x (n,true)) (remainder x n))
  let u := remainder x n * h^5 * l
  have t : u.IsHomogeneous (6*4) := ((remainder_hom x n).mul (a.pow 5)).mul lh
  have p : eval (branch x (n,false)) u = ratio x n^4 := by
    unfold u
    rw [map_mul,map_mul,map_pow,b,one_pow,mul_one,f,
      mul_div_cancel₀ _ (remainder_at o _ _)]
  have q : eval (branch x (n,true)) u = 1 := by
    simp only [u,map_mul,map_pow,b,one_pow,mul_one,g]
    exact mul_div_cancel₀ _ (remainder_at o _ _)
  have v (m : Node) : eval (branch x (m,false)) u =
      ratio x m^4 * eval (branch x (m,true)) u := by
    by_cases e : m = n
    · rw [e,p,q,mul_one]
    simp [u,remainder_other x e]
  obtain ⟨c,ch,cw⟩ := (extends_iff o s (le_refl 4) t).mpr v
  exact ⟨l,lh,c,ch,cw,by rw [mark,← pull_at,cw,p];exact pow_ne_zero _ (ratio_ne o _)⟩

end
end EPI.Incidence.Image
