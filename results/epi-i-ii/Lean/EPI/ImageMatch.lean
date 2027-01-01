import EPI.ImageBranches

/-! The ten independent matching equations cut out a space of dimension 6d−9 for every d at least four. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

open LinearMap
variable {K : Type*} [Field K] {x : Point K} {d : ℕ}

def relations (x : Point K) (d : ℕ) : forms K 2 (6*d) →ₗ[K] (Node → K) where
  toFun p i := samples (branch x) (6*d) p (i,false) -
    ratio x i ^ d * samples (branch x) (6*d) p (i,true)
  map_add' p q := by
    funext i
    simp only [map_add,Pi.add_apply,mul_add]
    ring
  map_smul' c p := by
    funext i
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def matched (x : Point K) (d : ℕ) := LinearMap.ker (relations x d)

theorem match_iff {p : forms K 2 (6*d)} :
    p ∈ matched x d ↔ ∀ i, eval (branch x (i,false)) p.val =
      ratio x i ^ d * eval (branch x (i,true)) p.val := by
  rw [matched,mem_ker,funext_iff]
  exact forall_congr' fun _ => sub_eq_zero

theorem pull_at (x : Point K) (p : H 3 K) (a : Fin 2 → K) :
    eval a (pull x p) = eval (atPair x a) p := by
  have e : ![a 0,a 1] = a := by funext i; fin_cases i <;> rfl
  exact e ▸ pull_eval x p (a 0) (a 1)

theorem range_le (o : Marked.Open x) (s : value Marked.system x = 0) (d : ℕ) :
    LinearMap.range (restrict x d) ≤ matched x d := by
  rintro _ ⟨p,rfl⟩
  rw [match_iff]
  intro i
  change eval _ (pull x p.val) = _ * eval _ (pull x p.val)
  have t : p.val.IsHomogeneous d := p.property
  rw [pull_at,pull_at,paired o s,t.eval_smul]

theorem relations_onto (o : Marked.Open x) (l : 4 ≤ d) :
    Function.Surjective (relations x d) := by
  intro f
  let y : Branch → K := fun e => if e.2 then 0 else f e.1
  have v : Fintype.card Branch = 20 := by decide
  obtain ⟨p,b⟩ := (branch_sep o).onto (show Fintype.card Branch ≤ 6*d+1 by omega) y
  refine ⟨p,?_⟩
  funext i
  simp [relations,b,y]

theorem matched_dimension (o : Marked.Open x) (l : 4 ≤ d) :
    finrank K (matched x d) + 10 = 6*d+1 := by
  have h := (relations x d).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (relations_onto o l),finrank_top,finrank_pi,
    show Fintype.card Node = 10 by decide,EPI.Leading.forms_rank,add_comm] at h
  exact h

end
end EPI.Incidence.Image
