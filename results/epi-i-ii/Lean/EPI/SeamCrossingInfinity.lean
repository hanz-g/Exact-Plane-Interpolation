import EPI.SeamCrossingPlane

/-! On the line at infinity the bounded homogenization reads exactly the top binary layer. -/
namespace EPI.Incidence.Coble.Crossing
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
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.JacobianOpen
open EPI.Incidence.Coble.PlaneOverlap
open EPI.Incidence.Coble.MarkedMeet
variable {K : Type u} [Field K] {v : Ten → K × K} {a b : Div}
variable {f g : Bin K} {z : Fin 2 → K}
open EPI.Incidence.Coble.Seam EPI.Leading
open EPIShared.ActualAtSitesMatrix

theorem infinite_value (f : Bin K) (n : ℕ) (P : Fin 3 → K) (e : P 0 = 0) :
    eval P (ValuedArc.form n f) = eval (markCoordinate (P 1,P 2)) (top n f) := by
  have l : (top n f).totalDegree < n + 1 :=
    Nat.lt_succ_of_le (homogeneousComponent_isHomogeneous n f).totalDegree_le
  rw [← unpack_pack (Or.inr l),Seam.unpack,Fintype.sum_sigma,ValuedArc.form,map_sum,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Seam.pack,top,coeff_homogeneousComponent,slot_degree]
  simp only [Seam.slot,index_monomial,
    map_mul,map_pow,eval_C,eval_X,e]
  by_cases t : k.val = n
  · rw [ite_eq_left t,Nat.sub_eq_zero_of_le t.ge,pow_zero,mul_one]
    rfl
  have m : n - k.val ≠ 0 := by omega
  simp [t,zero_pow m]

end
end EPI.Incidence.Coble.Crossing
