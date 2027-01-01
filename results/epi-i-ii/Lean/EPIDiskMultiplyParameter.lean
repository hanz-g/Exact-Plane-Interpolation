import EPIActualDiskSequence

/-! The injection agrees with multiplication by the actual disk parameter. -/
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

def lower (K : Type u) [Field K] (w : ℕ) : Base K (w+1) →+* Base K w :=
  Ideal.Quotient.lift (idealOf K (w+1)) (cut K w) (by
    intro p hp
    exact (cut_zero p).mpr ((pow_dvd_pow X (Nat.le_succ _)).trans
      (Ideal.mem_span_singleton.mp hp)))

theorem lower_cut (p : PowerSeries K) : lower K w (cut K (w+1) p) = cut K w p := rfl

theorem lower_onto : Function.Surjective (lower K w) := by
  intro y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨cut K (w+1) z,rfl⟩

theorem lower_marks :
    PlaneBase.change (lower K w) (coordinates (marks b (w+1))) = coordinates (marks b w) := by
  rw [mark_change]
  rfl

theorem lower_prepend (z : Rows K D w) (r : Rows K D (w+1))
    (h : truncate K D w z = lower K w ∘ truncate K D (w+1) r) :
    truncate K D (w+1) (prepend K D w z) = cut K (w+1) X • truncate K D (w+1) r := by
  let v := restoreRows K D (w+1) r
  have u : z = packRows K D w v := by
    apply truncate_inj
    rw [h,truncate_pack]
    rfl
  rw [u,prepend_pack,truncate_pack]
  funext i
  exact map_mul (cut K (w+1)) X (v i)

theorem lower_multiply (s : Γ(strict (marks b (w+1)) D,⊤))
    (t : Γ(strict (marks b w) D,⊤))
    (h : (polynomial (disk_sep e w) D t).val =
      MvPolynomial.map (lower K w) (polynomial (disk_sep e (w+1)) D s).val) :
    multiply e D w t = cut K (w+1) X • s := by
  apply (kernelEquiv (disk_sep e (w+1)) D).injective
  apply Subtype.ext
  change columnOf _ D _ = columnOf _ D _
  rw [_root_.map_smul]
  erw [← retrieve e D (w+1) (multiply e D w t),← retrieve e D (w+1) s,shift e D w t]
  apply lower_prepend
  erw [retrieve e D w t,retrieve e D (w+1) s]
  funext i
  change (polynomial (disk_sep e w) D t).val.coeff (slot i) = _
  rw [h,MvPolynomial.coeff_map]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.Disk
