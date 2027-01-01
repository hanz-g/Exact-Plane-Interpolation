import EPI.MatchJets

/-! Choose a single local parameter at each label. Every subset
inequality is preserved after one substitution, so the construction can
be carried out simultaneously for both sides and additional open tests. -/
namespace EPI.Matching
open Finset Module LinearMap
noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

open Filter
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {x : I → ℕ} {U : I → Submodule K V} {i : I}

def Fits (U : I → Submodule K V) (x : I → ℕ) :=
  ∀ X : Finset I, ∑ j ∈ X, x j ≤ size U X

omit [DecidableEq I] in
theorem whole_congr {X : Finset I} {T : I → Submodule K V}
    (e : ∀ j ∈ X, U j = T j) : whole U X = whole T X :=
  iSup_congr fun j => e j.val j.property

theorem whole_insert (U : I → Submodule K V) (X : Finset I) (i : I) :
    whole U (insert i X) = whole U X ⊔ U i := by
  have e : whole U {i} = U i := by
    refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le (⟨i,mem_singleton_self _⟩ :
      ↥({i} : Finset I)) le_rfl)
    rw [mem_singleton.mp j.property]
  rw [← union_singleton,whole_union,e]

theorem Fits.replace {T : I → Submodule K V} (h : Fits U x)
    (e : ∀ j, j ≠ i → T j = U j)
    (good : ∀ X : Finset I, finrank K ↥(whole U X ⊔ T i) =
      min (finrank K (whole U X)+x i) (finrank K ↥(whole U X ⊔ U i))) :
    Fits T x := by
  intro X
  by_cases t : i ∈ X
  · have eq : whole T (X.erase i) = whole U (X.erase i) :=
      whole_congr fun j hj => e j (mem_erase.mp hj).1
    have a := h X
    have b := h (X.erase i)
    have y := good (X.erase i)
    rw [← whole_insert,insert_erase t] at y
    have w : whole T X = whole U (X.erase i) ⊔ T i :=
      calc
        _ = whole T (insert i (X.erase i)) := by rw [insert_erase t]
        _ = _ := by rw [whole_insert,eq]
    rw [size,w,y,← sum_erase_add _ x t]
    exact le_min (Nat.add_le_add_right b _) ((sum_erase_add X x t).trans_le a)
  have eq : whole T X = whole U X :=
    whole_congr fun j hj => e j (fun k => t (k ▸ hj))
  rw [size,eq]
  exact h X

def chosen (U : I → Submodule K V) (M : I → K → Submodule K V)
    (J : Finset I) (p : I → K) (i : I) := if i ∈ J then M i (p i) else U i

def Grows (U : I → Submodule K V) (M : I → K → Submodule K V) (x : I → ℕ) :=
  ∀ (i : I) (A : Submodule K V), ∀ᶠ t in cofinite,
    finrank K ↥(A ⊔ M i t) = min (finrank K A+x i) (finrank K ↥(A ⊔ U i))

theorem Grows.step [Fintype I] {M : I → K → Submodule K V}
    (e : Grows U M x) {J : Finset I} (l : i ∉ J) {p : I → K}
    (h : Fits (chosen U M J p) x) :
    ∀ᶠ t in cofinite, Fits (chosen U M (insert i J) (Function.update p i t)) x := by
  let A := chosen U M J p
  have b : ∀ᶠ t in cofinite, ∀ X : Finset I, finrank K ↥(whole A X ⊔ M i t) =
      min (finrank K (whole A X)+x i) (finrank K ↥(whole A X ⊔ U i)) :=
    eventually_all.mpr fun X => e i _
  filter_upwards [b] with t g
  apply h.replace (i:=i)
  · intro j z
    simp [chosen,z]
  intro X
  have u : A i = U i := by simp [A,chosen,l]
  have r : chosen U M (insert i J) (Function.update p i t) i = M i t := by simp [chosen]
  rw [r,show chosen U M J p i = U i from u]
  exact g X


variable {W : Type*} [AddCommGroup W] [Module K W] [Fintype I] [Infinite K]
  {M : I → K → Submodule K V} {T : I → Submodule K W} {N : I → K → Submodule K W}

theorem together (hu : Fits U x) (ht : Fits T x) (e : Grows U M x) (f : Grows T N x)
    {G : I → K → Prop} (g : ∀ i, ∀ᶠ t in cofinite, G i t) (J : Finset I) :
    ∃ p : I → K, (∀ i ∈ J, G i (p i)) ∧
      Fits (chosen U M J p) x ∧ Fits (chosen T N J p) x := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,by simp,?_,?_⟩
    · unfold chosen;simpa using hu
    unfold chosen;simpa using ht
  | @insert i J l ih =>
    obtain ⟨p,b,c,d⟩ := ih
    obtain ⟨t,r,u,v⟩ := ((g i).and ((e.step l c).and (f.step l d))).exists
    refine ⟨Function.update p i t,?_,u,v⟩
    intro j hj
    by_cases h : j = i
    · subst j;simpa using r
    simpa [h] using b j ((mem_insert.mp hj).resolve_left h)

theorem choose_both (hu : Fits U x) (ht : Fits T x) (e : Grows U M x) (f : Grows T N x)
    {G : I → K → Prop} (g : ∀ i, ∀ᶠ t in cofinite, G i t) :
    ∃ p : I → K, (∀ i, G i (p i)) ∧
      Fits (fun i => M i (p i)) x ∧ Fits (fun i => N i (p i)) x := by
  obtain ⟨p,a,b,c⟩ := together hu ht e f g univ
  exact ⟨p,fun i => a i (mem_univ _),by unfold chosen at b;simpa using b,by unfold chosen at c;simpa using c⟩

end
end EPI.Matching
