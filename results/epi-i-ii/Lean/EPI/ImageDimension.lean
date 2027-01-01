import EPI.ImageNoFive

/-! Homogeneous plane forms in every degree and the linear pullback to the normalization. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

open LinearMap
variable {K : Type*} [Field K] {d n : ℕ}

instance form_finite (K : Type*) [Field K] (n d : ℕ) : Module.Finite K (forms K n d) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)

def cut (K : Type*) [Field K] (d : ℕ) : forms K 3 d →ₗ[K] forms K 2 d :=
  (trace.toLinearMap.domRestrict _).codRestrict _ fun p => trace_hom p.property

theorem cut_onto (K : Type*) [Field K] (d : ℕ) : Function.Surjective (cut K d) := by
  intro b
  exact ⟨⟨extend b.val,extend_hom b.property⟩,Subtype.ext (trace_extend _)⟩

def byY (K : Type*) [Field K] (d : ℕ) : forms K 3 d →ₗ[K] forms K 3 (d+1) :=
  ((LinearMap.mulLeft K (X 1 : H 3 K)).domRestrict _).codRestrict _ fun p => by
    have h : p.val.IsHomogeneous d := p.property
    rw [mem_homogeneousSubmodule,Nat.add_comm]
    exact (isHomogeneous_X K _).mul h

theorem byY_inj (K : Type*) [Field K] (d : ℕ) : Function.Injective (byY K d) := by
  intro p q e
  have y : X 1*p.val = X 1*q.val := congrArg Subtype.val e
  exact Subtype.ext (mul_left_cancel₀ (X_ne_zero _) y)

theorem exact_cut (K : Type*) [Field K] (d : ℕ) :
    LinearMap.ker (cut K (d+1)) = LinearMap.range (byY K d) := by
  ext p
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨g,e⟩ := (trace_zero p.val).mp (congrArg Subtype.val h)
    exact ⟨⟨g,divide 1 p.property e⟩,Subtype.ext e.symm⟩
  rintro ⟨q,rfl⟩
  exact Subtype.ext ((trace_zero _).mpr ⟨q.val,rfl⟩)

theorem form_zero (K : Type*) [Field K] (n : ℕ) :
    finrank K (forms K n 0) = 1 := by
  let u : forms K n 0 →ₗ[K] K :=
    (aeval (R:=K) (0 : Fin n → K)).toLinearMap.domRestrict _
  have s : Function.Surjective u := fun x => ⟨⟨C x,isHomogeneous_C _ _⟩,eval_C x⟩
  have k : Function.Injective u := by
    rw [← ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro p h
    exact Subtype.ext (constant_zero p.property (z:=0) h)
  exact (LinearEquiv.ofBijective u ⟨k,s⟩).finrank_eq.trans (finrank_self K)

theorem rank_step (K : Type*) [Field K] (d : ℕ) :
    finrank K (forms K 3 (d+1)) = (d+2) + finrank K (forms K 3 d) := by
  have a := (cut K (d+1)).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (cut_onto K _),finrank_top,exact_cut,
    LinearMap.finrank_range_of_inj (byY_inj K _),EPI.Leading.forms_rank] at a
  exact a.symm

theorem plane_size (K : Type*) [Field K] (d : ℕ) :
    finrank K (forms K 3 d) = (d+1)*(d+2)/2 := by
  induction d with
  | zero => exact form_zero K 3
  | succ d ih =>
    rw [rank_step,ih,show (d+1+1)*(d+1+2) = (d+1)*(d+2)+2*(d+2) by ring]
    omega

def restrict (x : Point K) (d : ℕ) : forms K 3 d →ₗ[K] forms K 2 (6*d) :=
  ((pull x).toLinearMap.domRestrict _).codRestrict _ fun p => pull_hom _ p.property

end
end EPI.Incidence.Image
