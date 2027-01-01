import EPI.ImageImplicit

/-! The complete restriction theorem in every degree d ≥ 4. All ten matching equations are independent and there are no other conditions. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

open LinearMap
variable {K : Type*} [Field K] {p : H 3 K} {x : Point K} {d : ℕ}

def multiple (a : Equation x p) (d : ℕ) :
    forms K 3 d →ₗ[K] forms K 3 (6+d) :=
  ((LinearMap.mulLeft K p).domRestrict _).codRestrict _ fun r => a.degree.mul r.property

theorem multiple_inj (a : Equation x p) (d : ℕ) : Function.Injective (multiple a d) :=
  fun _ _ h => Subtype.ext (mul_left_cancel₀ a.nonzero (congrArg Subtype.val h))

variable [CharZero K]

theorem Equation.exact (a : Equation x p) (o : Marked.Open x) (s : value Marked.system x = 0)
    (d : ℕ) : LinearMap.ker (restrict x (6+d)) = LinearMap.range (multiple a d) := by
  ext q
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨g,v,e⟩ := a.factor o s q.property (congrArg Subtype.val h)
    exact ⟨⟨g,v⟩,Subtype.ext e.symm⟩
  rintro ⟨g,rfl⟩
  exact Subtype.ext ((a.criterion o s _).mpr ⟨g.val,rfl⟩)

theorem kernel_dimension (o : Marked.Open x) (s : value Marked.system x = 0)
    (d : ℕ) : finrank K (LinearMap.ker (restrict x (6+d))) = (d+1)*(d+2)/2 := by
  obtain ⟨p,a⟩ := sextic o s
  rw [a.exact o s,finrank_range_of_inj (multiple_inj a d),plane_size]

theorem sextic_unique (o : Marked.Open x) (s : value Marked.system x = 0) :
    finrank K (LinearMap.ker (restrict x 6)) = 1 := kernel_dimension o s 0

theorem hilbert (o : Marked.Open x) (s : value Marked.system x = 0)
    (h : 4 ≤ d) : finrank K (LinearMap.range (restrict x d)) + 10 = 6*d+1 := by
  rcases le_or_gt d 5 with l|l
  · rw [low_onto o s h l]
    exact matched_dimension o h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ d from l)
  have t := (restrict x (6+n)).finrank_range_add_finrank_ker
  rw [kernel_dimension o s,plane_size,show (6+n+1)*(6+n+2) =
    (n+1)*(n+2)+2*(6*n+27) by ring] at t
  omega

theorem normalization (o : Marked.Open x) (s : value Marked.system x = 0)
    (h : 4 ≤ d) : LinearMap.range (restrict x d) = matched x d := by
  apply Submodule.eq_of_le_of_finrank_le (range_le o s d)
  have a := hilbert o s h
  have b := matched_dimension o h
  omega

theorem extends_iff (o : Marked.Open x) (s : value Marked.system x = 0)
    (h : 4 ≤ d) {u : H 2 K} (b : u.IsHomogeneous (6*d)) :
    (∃ f : H 3 K, f.IsHomogeneous d ∧ pull x f = u) ↔
      ∀ i, eval (branch x (i,false)) u = ratio x i^d * eval (branch x (i,true)) u := by
  let v : forms K 2 (6*d) := ⟨u,b⟩
  suffices (∃ f : H 3 K, f.IsHomogeneous d ∧ pull x f = u) ↔
      v ∈ LinearMap.range (restrict x d) by
    rw [this,normalization o s h,match_iff]
  constructor
  · rintro ⟨f,u,e⟩
    exact ⟨⟨f,u⟩,Subtype.ext e⟩
  rintro ⟨f,e⟩
  exact ⟨f,f.property,congrArg Subtype.val e⟩

end
end EPI.Incidence.Image
