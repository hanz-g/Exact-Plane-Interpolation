import EPIDiskMultiplyParameter

/-! Paper I, Lemma 3.1. Both maps on actual sections and their exact sequence. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (reduceMarks constantCoeff b)) (D : Div) (w : ℕ)

theorem realizes_shift :
    ∃ A : TangentBase.Reduction (marks b (w+1)) (lower K w) (marks b w),
      IsClosedImmersion A.i ∧
      ∃ k : strict (marks b w) D ≅ (pullback A.i).obj (strict (marks b (w+1)) D),
        ∀ s : Γ(strict (marks b (w+1)) D,⊤),
          multiply e D w (k.inv.app ⊤ (pullTop A.i (strict (marks b (w+1)) D) s)) =
          cut K (w+1) X • s := by
  obtain ⟨A⟩ := TangentBase.reduce_to (disk_sep e (w+1)) (lower_marks w)
  obtain ⟨k,r⟩ := change_read (lower K w) (disk_sep e (w+1)) (disk_sep e w) A.i
    A.plane (lower_marks w) D
  exact ⟨A,A.closed (lower_onto w),k,fun s => lower_multiply e D w s _ (r s)⟩

theorem consecutive :
    Function.Injective (multiply e D w) ∧
    Function.Exact (multiply e D w) (restrictTo e D (w+1)) ∧
    finrank K (imageAt e D (w+1)) =
      finrank K (Global D b (w+1)) - finrank K (Global D b w) ∧
    genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K (imageAt e D (w+1)) ∧
    finrank K (imageAt e D (w+1)) ≤ finrank K (imageAt e D w) := by
  refine ⟨multiply_injective e D w,Disk.exact e D w,?_,(bounds e D (w+1)).1,(bounds e D w).2⟩
  rw [← adjacent e D w,Nat.add_sub_cancel]

end
end EPI.Incidence.Coble.TwoWeights.Disk
