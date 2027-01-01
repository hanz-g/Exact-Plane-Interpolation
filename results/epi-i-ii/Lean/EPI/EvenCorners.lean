import EPI.EvenMotion

/-! A single family of realizable pencils handles every one of a finite
list of outer spaces, with all the auxiliary zero restrictions. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}


open EPI.Leading EPI.Matching EPI.Polar Filter Conic
namespace SplitPencil
variable {p r k x y z t l n : K} {v : Diagram}

open BiranII
variable [CharZero K] {I T : Type*} [DecidableEq I] [Fintype I] [Finite T]
  {V : T → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, FiniteDimensional K (V i)]
  (o : I → Cluster K) (b : I → ℕ)
  (A : ∀ t : T, ∀ i, V t →ₗ[K] Layer K (2*b i))

theorem corners (S : Finset I) :
    ∃ W : ∀ i, Submodule K (Layer K (2*b i)),
      (∀ i ∈ S, ∃ u : Choice (o i), W i = window u.a u.b u.c u.d (b i)) ∧
      ∀ t J, bestCorner (outerCount (A t)) (fun i => (b i : ℤ)) S J
        (restrictedCount (A t) W S J) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ⊥,by simp,fun t J => ?_⟩
    rw [restrictedCount,accepted,common_empty,top_inf_eq]
    exact best_empty _ _ _
  | @insert i S hi ih =>
    obtain ⟨W,g,h⟩ := ih
    let H := fun z : T × Finset I =>
      (accepted (A z.1) W S ⊓ zerosOn (A z.1) z.2 : Submodule K (V z.1)).map (A z.1 i)
    obtain ⟨u,hu⟩ := positioned (o i) (m:=fun _ => b i) H
    let L := window u.a u.b u.c u.d (b i)
    let W' := Function.update W i L
    have w : W' i = L := Function.update_self i L W
    have e (t : T) : accepted (A t) W' S = accepted (A t) W S :=
      update_preserves (A t) W hi L
    have f (t : T) (J : Finset I) :
        restrictedCount (A t) W' S J = restrictedCount (A t) W S J := by
      rw [restrictedCount,e];rfl
    refine ⟨W',?_,fun t J => ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with he|hs
      · subst j
        exact ⟨u,w⟩
      · have ne : j ≠ i := fun e => hi (e ▸ hs)
        simpa only [W',Function.update_of_ne ne] using g j hs
    have p := (step_positions (A t) W' S J i).2.mpr (by
      rw [e,w]
      exact (hu (t,J)).2)
    have c : codim L = b i := (hu (t,J)).1
    rw [f,f,w,c] at p
    rw [p]
    exact best_insert hi (h t J) (h t (insert i J))


theorem simultaneous :
    ∃ u : ∀ i, Choice (o i), ∀ t, bestCorner (outerCount (A t)) (fun i => (b i : ℤ))
      Finset.univ ∅
      (finrank K (accepted (A t)
        (fun i => window (u i).a (u i).b (u i).c (u i).d (b i)) Finset.univ) : ℤ) := by
  obtain ⟨W,h,z⟩ := corners o b A Finset.univ
  choose u w using fun i => h i (Finset.mem_univ i)
  have a : W = fun i => window (u i).a (u i).b (u i).c (u i).d (b i) := funext w
  refine ⟨u,fun t => ?_⟩
  have e := z t ∅
  rw [restrictedCount,zerosOn,common_empty,inf_top_eq,a] at e
  exact e

end SplitPencil

end
end EPI.Quartet
