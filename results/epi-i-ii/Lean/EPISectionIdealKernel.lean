import EPIExtensionRow

/-! A lifted ideal is the inverse image of the principal ideal in the
central fibre. No choice of a lift of a local equation is needed. -/
namespace EPI.ExtRow
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B Q N J : C} (D : ExtRow A Q) (b : B ⟶ Q)
  (q : Q ⟶ N) (w : b ≫ q = 0)
  (h : IsLimit (KernelFork.ofι b w))

include w in
theorem preimage_zero :
    pullback.fst D.p b ≫ D.p ≫ q = 0 := by
  rw [pullback.condition_assoc,w,comp_zero]

def preimage_kernel (l : IsLimit (KernelFork.ofι b w)) : IsLimit (KernelFork.ofι _ (D.preimage_zero b q w)) := by
  have : Mono b := mono_of_isLimit_fork l
  refine KernelFork.IsLimit.ofι' _ _ ?_
  intro V x hx
  obtain ⟨y,hy⟩ := KernelFork.IsLimit.lift' l (x ≫ D.p) (by rw [Category.assoc,hx])
  exact ⟨pullback.lift x y hy.symm,pullback.lift_fst _ _ _⟩

include h in
theorem preimage_iso (j : J ⟶ D.E) (r : j ≫ D.p ≫ q = 0)
    (hj : IsLimit (KernelFork.ofι j r)) :
    ∃ e : pullback D.p b ≅ J, e.hom ≫ j = pullback.fst D.p b :=
  ⟨IsLimit.conePointUniqueUpToIso (D.preimage_kernel b q w h) hj,
    IsLimit.conePointUniqueUpToIso_hom_comp (D.preimage_kernel b q w h) hj
      WalkingParallelPair.zero⟩

end
end EPI.ExtRow
