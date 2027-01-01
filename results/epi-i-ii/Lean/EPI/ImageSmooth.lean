import EPI.ImageDerivative

/-! Smoothness off the marks from the local inverse identities on dual numbers and Euler's formula. The linearized inverse cannot inject three tangent coordinates into two. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {x : Point K} {F : H 3 K}
    {P : Fin 3 → K} {q : Fin 2 → H 3 K}

def jacobian (q : Fin 2 → H 3 K) (P : Fin 3 → K) :
    (Fin 3 → K) →ₗ[K] (Fin 2 → K) := LinearMap.pi fun i => diff P (q i)

theorem atRing_jet (x : Point K) (a : Fin 2 → K) :
    atRing x (fun i => jet (a i) 0) = fun i => jet (atPair x a i) 0 :=
  (atRing_map x a (Algebra.ofId K (D K))).symm

variable [CharZero K]

theorem atPair_ne (o : Marked.Open x) (s : value Marked.system x = 0)
    {a : Fin 2 → K} (h : a ≠ 0) : atPair x a ≠ 0 := by
  apply Marked.base_free o s
  by_contra! v
  exact h (by funext i;fin_cases i;exact v.1;exact v.2)

theorem tangent_vertical (a : Equation x F) (o : Marked.Open x)
    (s : value Marked.system x = 0) (w : InverseChart x P q)
    (e : eval P F = 0) (u : Fin 3 → K) (d : diff P F u = 0)
    (b : jacobian q P u = 0) :
    Parallel (atPair x (fun i => eval P (q i))) u := by
  have f : aeval (vary P u) F = 0 := by rw [aeval_jet,e,d,jet_zero]
  have c : (fun i => aeval (vary P u) (q i)) = fun i => jet (eval P (q i)) 0 := by
    funext i
    rw [aeval_jet,show diff P (q i) u = 0 from congrFun b i]
  intro i j
  have h := a.local_inverse o s w _ f i j
  rw [c,atRing_jet,vary,vary,jet_mul,jet_mul] at h
  simpa using congrArg TrivSqZeroExt.snd h

theorem vertical_zero (w : InverseChart x P q) (u : Fin 3 → K)
    (e : Parallel u P) (n : P ≠ 0) (b : jacobian q P u = 0) : u = 0 := by
  obtain ⟨c,rfl⟩ := e.scale n
  obtain ⟨i,l⟩ := Function.ne_iff.mp w.2.1
  have t : diff P (q i) (c • P) = 0 := congrFun b i
  change eval P (q i) ≠ 0 at l
  rw [map_smul,diff_euler (w.1 i),smul_eq_mul] at t
  have z := (mul_eq_zero.mp t).resolve_right (mul_ne_zero (by norm_num) l)
  rw [z,zero_smul]

theorem Equation.smooth_away (a : Equation x F) (o : Marked.Open x)
    (s : value Marked.system x = 0) (e : eval P F = 0) (t : ¬OnMark x P) :
    ∃ i, eval P (pderiv i F) ≠ 0 := by
  obtain ⟨q,w⟩ := chart a o s e t
  have n : P ≠ 0 := by
    intro y
    apply t
    exact ⟨none,by intro i j;rw [y];simp⟩
  by_contra! h
  have r : Function.Injective (jacobian q P) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u b
    have f := tangent_vertical a o s w e u (by rw [diff_zero h,LinearMap.zero_apply]) b
    have g : Parallel (atPair x (fun i => eval P (q i))) P :=
      a.local_inverse o s w P (by rw [aeval_eq_eval,e])
    obtain ⟨c,l⟩ := f.symm.scale (atPair_ne o s w.2.1)
    apply vertical_zero w u _ n b
    intro i j
    rw [l,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc,g,← mul_assoc]
  have z := LinearMap.finrank_le_finrank_of_injective r
  simp at z

end
end EPI.Incidence.Image
