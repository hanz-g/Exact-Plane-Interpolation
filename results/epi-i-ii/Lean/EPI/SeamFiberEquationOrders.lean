import EPI.SeamFiberEquationCompare

/-! The four exponent lists force a first exceptional on the slow side and precisely the other nine on the fast side. -/
namespace EPI.Incidence.Coble.FiberEquation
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
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.TotalFormula
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}
def lineOrders := ordersOf (systemClass 1 1 0)
def oldOrders := ordersOf (systemClass 1 0 1)

theorem slow_sum : ordersOf J = ordersOf Cusp.slow + lineOrders := by
  funext j
  by_cases t : j = 0 <;> simp [ordersOf,J,Cusp.slow,lineOrders,systemClass,t]

theorem fast_sum :
    lineOrders + (fun j => ordersOf J j * 11) = ordersOf Cusp.fast + oldOrders := by
  funext j
  by_cases t : j = 0 <;> simp [ordersOf,J,Cusp.fast,lineOrders,oldOrders,systemClass,t]

theorem first_only (W : Ten → Fin 2 → K) :
    ExceptionalWeight.weight W lineOrders = ExceptionalWeight.point W 0 := by
  rw [ExceptionalWeight.weight,Finset.prod_eq_single_of_mem 0 (Finset.mem_univ _)]
  · exact pow_one _
  intro l _ t
  simp [lineOrders,ordersOf,systemClass,t]

theorem old_only (W : Ten → Fin 2 → K) :
    ExceptionalWeight.weight W oldOrders =
      ∏ j ∈ Finset.univ.erase (0 : Ten), ExceptionalWeight.point W j := by
  rw [ExceptionalWeight.weight,← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Ten)),
    show oldOrders 0 = 0 from rfl,pow_zero,one_mul]
  apply Finset.prod_congr rfl
  intro i h
  simp [oldOrders,ordersOf,systemClass,(Finset.mem_erase.mp h).1]

end
end EPI.Incidence.Coble.FiberEquation
