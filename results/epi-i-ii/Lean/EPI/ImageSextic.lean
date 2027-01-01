import EPI.ImageMatch

/-! The quartic and quintic restrictions give all matching forms. Degree six is the first degree with any relation. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

open LinearMap
variable {K : Type*} [Field K] [CharZero K] {x : Point K} {d : ℕ}

theorem low_inj (o : Marked.Open x) (s : value Marked.system x = 0) (h : d ≤ 5) :
    Function.Injective (restrict x d) := by
  rw [← ker_eq_bot,ker_eq_bot']
  intro p v
  exact Subtype.ext (noFive o s p.property h (congrArg Subtype.val v))

theorem low_onto (o : Marked.Open x) (s : value Marked.system x = 0)
    (a : 4 ≤ d) (b : d ≤ 5) :
    LinearMap.range (restrict x d) = matched x d := by
  apply Submodule.eq_of_le_of_finrank_le (range_le o s _)
  have r := matched_dimension o a
  rw [LinearMap.finrank_range_of_inj (low_inj o s b),plane_size]
  interval_cases d <;> omega

theorem lift_quartic (o : Marked.Open x) (s : value Marked.system x = 0)
    {p : H 2 K} (h : p.IsHomogeneous 24)
    (v : ∀ i, eval (branch x i) p = 0) :
    ∃ f : H 3 K, f.IsHomogeneous 4 ∧ pull x f = p := by
  let z : forms K 2 (6*4) := ⟨p,h⟩
  have u : z ∈ LinearMap.range (restrict x 4) := by
    rw [low_onto o s (le_refl _) (by decide),match_iff]
    exact fun i => (v _).trans (by change 0 = _ * eval _ p; rw [v,mul_zero])
  obtain ⟨f,g⟩ := u
  exact ⟨f.val,f.property,congrArg Subtype.val g⟩

structure Equation (x : Point K) (p : H 3 K) : Prop where
  degree : p.IsHomogeneous 6
  nonzero : p ≠ 0
  vanishes : pull x p = 0

omit [CharZero K] in
theorem sextic (o : Marked.Open x) (s : value Marked.system x = 0) :
    ∃ p : H 3 K, Equation x p := by
  have h := (restrict x 6).finrank_range_add_finrank_ker
  have l := Submodule.finrank_mono (range_le o s 6)
  have r := matched_dimension o (d:=6) (by decide)
  rw [plane_size] at h
  have t : LinearMap.ker (restrict x 6) ≠ ⊥ := by
    intro t
    rw [t,finrank_bot] at h
    omega
  obtain ⟨p,v,c⟩ := (Submodule.ne_bot_iff _).mp t
  exact ⟨p.val,p.property,fun e => c (Subtype.ext e),congrArg Subtype.val (mem_ker.mp v)⟩

end
end EPI.Incidence.Image
