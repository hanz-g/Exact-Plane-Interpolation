import EPIEllipticAbsoluteJets
import EPIEllipticTorusEvaluation

/-! On the entire space of unfiltered characters the kernel of the ordinary Taylor restriction is the computed space. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)

open PowerSeries Module
variable {D : Coble.Div} {A : Powers} {z : ℚ}

variable {n o : ℕ} {l : ℕ → ℤ}
open scoped LaurentSeries
open EPI.Incidence.Coble.SmoothingWithArcs

open LinearMap
open scoped TensorProduct Classical
namespace Torus
variable (s : Torus K D)

def characters (n : ℕ) := solutions n (n-2*(numbers D).x) (n-(numbers D).x) (parameter K)
    (unitMap (includePS K) (s.rho n))

theorem finite_characters (b : Balanced n (n-2*(numbers D).x) l) (p : 0 < n) :
    FiniteDimensional (LaurentSeries K) (s.characters n) :=
  (fourierEquiv b (N:=(n:ℤ)-(numbers D).x) (by ring) p _ _ 1).symm.finiteDimensional

variable [CharZero K] (b : Balanced n (n-2*(numbers D).x) l) (p : 0 < n)

def taylor : s.characters n →ₗ[LaurentSeries K] Rows (LaurentSeries K) n :=
  s.localMap b p _ (fun t => t.property)

theorem taylor_test (A : Powers) (z : ℚ) (o : ℕ) (x : s.characters n) :
    x ∈ ker (readJet (rows A.a z o) (s.taylor b p)) ↔ x.val ∈ s.space A z n o := by
  rw [mem_readJet,s.mem b p (c:=x.val) x.property]
  constructor
  · intro h j d
    exact h ⟨j,by omega⟩
  intro h j
  exact h j (Nat.le_of_lt_succ j.isLt)

def taylorKernel (A : Powers) (z : ℚ) (o : ℕ) :
    ker (readJet (rows A.a z o) (s.taylor b p)) ≃ₗ[LaurentSeries K] s.space A z n o where
  toFun x := ⟨x.val.val,(s.taylor_test b p A z o x.val).mp x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,(s.taylor_test b p A z o ⟨x.val,x.property.1⟩).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Torus

end
end EPI.Elliptic
