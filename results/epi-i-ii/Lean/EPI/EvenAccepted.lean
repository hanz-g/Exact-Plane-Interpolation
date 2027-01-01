import EPI.EvenAllowed

/-! An exact realization of the even restrictions inside the original
central jet kernel. Zero traces raise the imposed order by one. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap SplitPencil
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)

variable [CharZero K] (u : Arrangement q)

omit [CharZero K] in
theorem trace_zero (i : Even q) (x : free C q F) :
    evenTrace C q F i x = 0 ↔ F i.val (q i.val).v.l x.val = 0 := by
  have a := even_formula C q F i x
  constructor
  · intro h
    rw [h,map_zero,mul_zero] at a
    exact (form_injective K _) (a.symm.trans (map_zero _).symm)
  · intro h
    rw [h,map_zero] at a
    exact form_injective K _ ((mul_left_cancel₀ (q i.val).fixed_ne
      (a.trans (mul_zero _).symm)).trans (map_zero _).symm)

omit [CharZero K] in
theorem zero_conditions (J : Finset (Even q)) (x : free C q F) :
    x ∈ zerosOn (evenTrace C q F) J ↔
      ∀ i ∈ J, F i.val (q i.val).v.l x.val = 0 := by
  simp only [zerosOn,mem_common,mem_ker,trace_zero]

variable [Fintype I]

theorem actual (x : free C q F) :
    x ∈ accepted (evenTrace C q F) (screens q u) Finset.univ ↔
      x.val ∈ ker (T C (rebase q u) F 0) := by
  simp only [accepted,mem_common,Finset.mem_univ,true_implies,Submodule.mem_comap,
    see_window,central]
  constructor
  · intro h
    have a := (free_iff C q F x.val).mp x.property
    refine ⟨a.1,fun i j => ?_⟩
    by_cases z : (q i).v.core.even = true ∧ j = (q i).v.l
    · rw [z.2]
      exact h ⟨i,z.1⟩
    · rw [away q u i j z]
      exact a.2 i j
  · exact fun h i => h.2 _ _

theorem actual_kernel :
    ker (T C (rebase q u) F 0) =
      (accepted (evenTrace C q F) (screens q u) Finset.univ).map (free C q F).subtype := by
  ext x
  constructor
  · intro h
    exact ⟨⟨x,in_free C q F u h⟩,(actual C q F u _).mpr h,rfl⟩
  · rintro ⟨y,h,rfl⟩
    exact (actual C q F u y).mp h

theorem actual_dim : k C (rebase q u) F =
    finrank K (accepted (evenTrace C q F) (screens q u) Finset.univ) := by
  rw [k,actual_kernel,Submodule.finrank_map_subtype_eq]

end Cluster

end
end EPI.Quartet
