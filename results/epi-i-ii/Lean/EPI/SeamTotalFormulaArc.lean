import EPI.SeamTotalFormulaField

/-! Compute the two lists of integral exponents from the simultaneous normalized arc. -/
namespace EPI.Incidence.Coble.TotalFormula
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.Saturation
open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet Image
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}
theorem fast_index {v : Ten → K × K} {q s : Bin K} (a : StrictCurve.Orders v q s) (j : Ten) :
    ExactOrder (v j) q (ordersOf Cusp.fast j) := by
  rcases cases_index j with rfl|⟨r,rfl⟩
  · exact a.first_fast
  simpa only [Cusp.fast,ordersOf,systemClass,ite_eq_right (index_ne r),Int.toNat_natCast]
    using a.old_fast r

theorem slow_index {v : Ten → K × K} {q s : Bin K} (a : StrictCurve.Orders v q s) (j : Ten) :
    ExactOrder (v j) s (ordersOf Cusp.slow j) := by
  rcases cases_index j with rfl|⟨r,rfl⟩
  · exact a.first_slow
  simpa only [Cusp.slow,ordersOf,systemClass,ite_eq_right (index_ne r),Int.toNat_natCast]
    using a.old_slow r

variable [CharZero K]
theorem fast_exact (a : StrictCurve.Global V W) :
    ExceptionalWeight.Exact W (ordersOf Cusp.fast) (whole V.more.affineFast) := by
  intro j i
  have h := fast_index a.orders j
  rcases cases_index j with rfl|⟨r,rfl⟩
  · obtain ⟨b,l,_⟩ := a.changes.first i
    exact ⟨_,l.fast.curve,geometric_cancel h i (Y.at_first i).equation⟩
  obtain ⟨b,l,_⟩ := a.changes.old r i
  rw [show ordersOf Cusp.fast (indexOf r) = 21 by simp [ordersOf,Cusp.fast,systemClass,index_ne r]] at h ⊢
  exact ⟨_,l.fast.curve,geometric_cancel h i (Y.at_old r i).equation⟩

theorem slow_exact (a : StrictCurve.Global V W) :
    ExceptionalWeight.Exact W (ordersOf Cusp.slow) (whole V.more.affineSlow) := by
  intro j i
  have h := slow_index a.orders j
  rcases cases_index j with rfl|⟨r,rfl⟩
  · obtain ⟨b,l,_⟩ := a.changes.first i
    exact ⟨_,l.slow.curve,geometric_cancel h i (V.slow.first_eq i).member⟩
  obtain ⟨b,l,_⟩ := a.changes.old r i
  rw [show ordersOf Cusp.slow (indexOf r) = 2 by simp [ordersOf,Cusp.slow,systemClass,index_ne r]] at h ⊢
  exact ⟨_,l.slow.curve,geometric_cancel h i (V.slow.old_eq r i).member⟩

end
end EPI.Incidence.Coble.TotalFormula
