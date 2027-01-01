import EPIDiskSections

/-! Specialization of the section is the ordinary degree-zero column. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (reduceMarks constantCoeff b)) (D : Div) (w : ℕ)

def atZero (K : Type u) [Field K] (w : ℕ) : Base K w →+* K :=
  Ideal.Quotient.lift (idealOf K w) constantCoeff (by
    intro p hp
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hp
    change constantCoeff p = 0
    rw [ht,map_mul,map_pow,constantCoeff_X,zero_pow (Nat.succ_ne_zero w),zero_mul])

theorem zero_cut (p : PowerSeries K) : atZero K w (cut K w p) = constantCoeff p := rfl

theorem central (b : Ten → PowerSeries K × PowerSeries K) :
    PlaneBase.change (atZero K w) (coordinates (marks b w)) =
      coordinates (reduceMarks constantCoeff b) := by
  rw [mark_change]
  rfl

theorem zero_row (z : Rows K D w) :
    residueRows K D w z = Seam.unpack (atZero K w ∘ truncate K D w z) := by
  rw [← rows_split z,truncate_pack,read_residue,central_value]
  rfl

theorem retrieve (s : Γ(strict (marks b w) D,⊤)) :
    truncate K D w (sectionsEquiv e D w s).val = columnOf (disk_sep e w) D s := by
  exact congrArg Subtype.val ((rowsEquiv D b w).apply_symm_apply
    (kernelEquiv (disk_sep e w) D s))

theorem residue_value (s : Γ(strict (marks b w) D,⊤)) :
    residueRows K D w (sectionsEquiv e D w s).val =
      MvPolynomial.map (atZero K w) (polynomial (disk_sep e w) D s).val := by
  rw [zero_row,retrieve,← unpack_map,unpack_columnOf]

end
end EPI.Incidence.Coble.TwoWeights.Disk
