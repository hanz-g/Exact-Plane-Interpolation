import EPICentralExceptionalChart
import EPIExceptionalTaylorOrders

/-! A scalar kernel for all exceptional tests, with the size of its target. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open MvPolynomial
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam
open EPIPaperI.ActualInitialWeightIdeals
universe u v w
variable {K : Type u} [Field K] {B : Type w} [CommRing B]

open PlaneBlowup


attribute [local instance 2100] Field.toCommRing
open MarkedCharts MarkedSlice

namespace CentralJets
variable {v : Ten → K × K} {A : Div} {f : Bin K} {m : ℕ}
  (U : Actual v A f) (D : Div) (l : Ten) (z : TestRow A → K)

def depth (A D : Div) (l : Ten) (j : ℕ) := ordersOf D l - ordersOf A l * j

abbrev SiteRows (K : Type u) (A D : Div) (l : Ten) (m : ℕ) :=
  (j : Fin (m+1)) → Fin (depth A D l j) → Fin (ordersOf A l) → K

variable [Infinite K]

def localRows (h : Avoids v A f l) (m : ℕ) :
    (Fin (m+1) → Coord f) →ₗ[K] SiteRows K A D l m :=
  let H := chartEq v A f l 0
  let T := shiftMap (trace U l 0 H rfl) 1 (res H (correction z l 0)) m
  LinearMap.pi fun j =>
    let n := depth A D l j
    let I := Ideal.span ({res H (X 0 ^ n)} : Set (Coord H))
    let E := Radial.planeRows (U.order l) h n
    E.toLinearMap.comp ((Ideal.Quotient.mkₐ K I).toLinearMap.comp ((LinearMap.proj j).comp T))

theorem row_zero (h : Avoids v A f l) (u : Fin (m+1) → Coord f) (j : Fin (m+1)) :
    localRows U D l z h m u j = 0 ↔
      res _ (X 0) ^ depth A D l j ∣
        shift 1 (res _ (correction z l 0)) (trace U l 0 _ rfl ∘ u) j := by
  let H := chartEq v A f l 0
  let n := depth A D l j
  let I := Ideal.span ({res H (X 0 ^ n)} : Set (Coord H))
  let E := Radial.planeRows (U.order l) h n
  change E (Ideal.Quotient.mk I _) = 0 ↔ _
  rw [map_eq_zero_iff E E.injective,Ideal.Quotient.eq_zero_iff_mem]
  unfold I
  rw [Ideal.mem_span_singleton,map_pow]
  rfl

theorem localRows_zero (h : Avoids v A f l) (u : Fin (m+1) → Coord f) :
    localRows U D l z h m u = 0 ↔ u ∈ localTest U D l 0 _ rfl (correction z l 0) m := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  let H := chartEq v A f l 0
  let w := trace U l 0 H rfl ∘ u
  let g := res H (correction z l 0)
  change localRows U D l z h m u j = 0 ↔ shift (res H (X 0 ^ ordersOf A l)) g w j ∈
    Ideal.span ({res H (X 0 ^ ordersOf D l)} : Set (Coord H))
  rw [row_zero,Ideal.mem_span_singleton,map_pow,map_pow]
  exact (radial_hasse (Radial.radius_regular (U.order l)) g w j).symm

theorem siteRows_size (K : Type u) [Field K] (A D : Div) (l : Ten) (m : ℕ) :
    Module.finrank K (SiteRows K A D l m) =
      ∑ j : Fin (m+1), depth A D l j * ordersOf A l := by
  simp [SiteRows,Module.finrank_pi_fintype]

def rows (h : ∀ l, Avoids v A f l) (m : ℕ) :
    (Fin (m+1) → Coord f) →ₗ[K] ((l : Ten) → SiteRows K A D l m) :=
  LinearMap.pi fun l => localRows U D l z (h l) m

theorem charts_kernel (h : ∀ l, Avoids v A f l) (m : ℕ) :
    charts U D z m = LinearMap.ker (rows U D z h m) := by
  rw [charts_one U D z h]
  ext u
  rw [Submodule.mem_iInf,LinearMap.mem_ker,funext_iff]
  exact forall_congr' fun l => (localRows_zero U D l z (h l) u).symm

theorem space_kernel (h : ∀ l, Avoids v A f l) (s : Bin K) (q p a c m : ℕ) :
    space U D s z q p a c m =
      boundedFamily f D.1.toNat f.totalDegree m ⊓
        (filtered (profileIdeals (res f s) q p a c) m).restrictScalars K ⊓
          LinearMap.ker (rows U D z h m) := by
  rw [space,charts_kernel U D z h]

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
