import EPI.ImageSextic

/-! A homogeneous inverse of degree four, obtained from the twenty branch factors and complete quartic restriction. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {x : Point K} {a b : Fin 2 → K}

def conductor (x : Point K) : H 2 K :=
  ∏ i, vanishAt (branch x i)

theorem conductor_hom (x : Point K) : (conductor x).IsHomogeneous 20 := by
  simpa [conductor,show Fintype.card Branch = 20 by decide,Branch,Node] using
    IsHomogeneous.prod univ (fun i => vanishAt (branch x i)) (fun _ => 1)
      (fun _ _ => linear_vanish _)

theorem conductor_at (x : Point K) (i : Branch) : eval (branch x i) (conductor x) = 0 := by
  rw [conductor,map_prod]
  exact prod_eq_zero (mem_univ i) (by rw [vanishing,wedge,mul_comm,sub_self])

theorem conductor_outside (x : Point K) (a : Fin 2 → K) :
    eval a (conductor x) ≠ 0 ↔ ∀ i, wedge a (branch x i) ≠ 0 := by
  simp [conductor,prod_ne_zero_iff,vanishing]

theorem conductor_ne (o : Marked.Open x) : conductor x ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  let j : Branch := (i.1,!i.2)
  have h : j ≠ i := by intro e; exact (Bool.not_eq_self _).mp (congrArg Prod.snd e)
  have e := (branch_sep o).distinct j i h
  intro g
  rw [← vanishing,g,map_zero] at e
  exact e rfl

variable [CharZero K]

/-- The two restrictions have the same nonzero multiplier and become
the original homogeneous coordinates after cancellation. -/
structure Inverse (x : Point K) (r : H 2 K) (q : Fin 2 → H 3 K) : Prop where
  type : ∀ j, (q j).IsHomogeneous 4
  equations : ∀ j, pull x (q j) = r*X j

theorem inverse (o : Marked.Open x) (s : value Marked.system x = 0)
    (g : H 2 K) (h : g.IsHomogeneous 3) :
    ∃ q, Inverse x (conductor x*g) q := by
  have u (j : Fin 2) : (conductor x*g*X j).IsHomogeneous 24 :=
    ((conductor_hom x).mul h).mul (isHomogeneous_X K _)
  have z (j : Fin 2) (i) : eval (branch x i) (conductor x*g*X j) = 0 := by
    rw [map_mul,map_mul,conductor_at,zero_mul,zero_mul]
  choose q t e using fun j => lift_quartic o s (u j) (z j)
  exact ⟨q,t,e⟩

theorem birational (o : Marked.Open x) (s : value Marked.system x = 0) :
    ∃ r : H 2 K, r ≠ 0 ∧ r.IsHomogeneous 23 ∧ ∃ q, Inverse x r q :=
  ⟨conductor x*X 1^3,mul_ne_zero (conductor_ne o) (pow_ne_zero _ (X_ne_zero _)),
    (conductor_hom x).mul (isHomogeneous_X_pow 1 3),inverse o s _ (isHomogeneous_X_pow 1 3)⟩

omit [CharZero K] in
theorem Inverse.recovers {q : Fin 2 → H 3 K} {r : H 2 K} (h : Inverse x r q)
    (a : Fin 2 → K) : (fun j => eval (atPair x a) (q j)) = eval a r • a := by
  funext i
  rw [← pull_at,h.equations,map_mul,eval_X,Pi.smul_apply,smul_eq_mul]

theorem inverse_at (o : Marked.Open x) (s : value Marked.system x = 0)
    (u : eval a (conductor x) ≠ 0) :
    ∃ r q, Inverse x r q ∧ eval a r ≠ 0 := by
  have y : a 1 ≠ 0 := by
    have t := (conductor_outside _ _).mp u (none,true)
    simpa [wedge,branch] using t
  obtain ⟨q,h⟩ := inverse o s _ (isHomogeneous_X_pow 1 3)
  exact ⟨_,q,h,by rw [map_mul,map_pow,eval_X];exact mul_ne_zero u (pow_ne_zero 3 y)⟩

end
end EPI.Incidence.Image
