import EPIPaperICommonApplicationPrepared
import BiranIIRenamePlane
/-! Markings may be sorted separately for each test, without changing its size, critical degree, or generic dimension. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}

structure Critical (D : Div) (m : ℝ) : Prop where
  placed : Slots.placed D.2
  positive : ∀ j, 0 < ordersOf D j
  degree : testDegree (ordersOf D) D.1.toNat
  size : m = SmoothingWithArcs.size (ordersOf D)

theorem data_orders (n : TenOrders) (d : ℕ) : ordersOf (planeData n d) = n := by
  funext j
  simp [ordersOf,planeData]

theorem permuted {n : TenOrders} {d : ℕ} {σ : Equiv.Perm Ten}
    (p : ∀ j, 0 < n j) (e : testDegree n d) (h : Slots.placed (fun j => (n (σ j):ℤ))) :
    Critical (planeData (n ∘ σ) d) (SmoothingWithArcs.size n) := by
  refine ⟨h,?_,?_,?_⟩
  · rw [data_orders]
    exact fun j => p (σ j)
  · rw [data_orders,testDegree,rename_length]
    simpa only [testDegree,planeData,Int.toNat_natCast] using e
  rw [data_orders,SmoothingWithArcs.size,SmoothingWithArcs.size]
  congr 1
  exact (rename_radius σ (realOrders n)).symm

theorem upper_of_exact {n : TenOrders} {d l : ℕ} {σ : Equiv.Perm Ten}
    (h : ExactOnDisk v (planeData (n ∘ σ) d) l) : upperAt n d := by
  have k := h.1
  rw [data_orders,genericDim_rename,rename_length,show (planeData (n ∘ σ) d).1.toNat = d
    from Int.toNat_natCast _] at k
  exact k.le


end
end EPI.Incidence.Coble.TwoWeights.Applications
