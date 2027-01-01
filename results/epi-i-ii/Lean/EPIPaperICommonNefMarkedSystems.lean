import EPIPaperICommonNefOneShift

/-! An additive system of plane classes on an actual surface. The intersection tests range over every effective Cartier divisor. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
variable {ι : Type*} [Fintype ι] {w : ι → ℝ}


open scoped Classical

abbrev Marks (ι : Type*) (X : Scheme.{u}) := (ℕ × (ι → ℕ)) →+ Additive (LineBundleClass X)

variable (P : Marks ι X)

def system (t : ℕ) (m : ι → ℕ) : LineBundleClass X := (P (t,m)).toMul

omit [Fintype ι] in
theorem add_system (t d : ℕ) (m b : ι → ℕ) :
    system P (t+d) (m+b) = system P t m * system P d b :=
  congrArg Additive.toMul (map_add P (t,m) (d,b))

omit [Fintype ι] in
theorem empty_coordinates : system P 0 0 = 1 :=
  congrArg Additive.toMul (map_zero P)

def Standard : Prop :=
  ∀ t m, euler K (system P t m) = expected t m ∧
    expected t m ≤ (betti K (system P t m) 0 : ℤ)

def along (R : LineBundleClass X) (w : ι → ℝ) :=
  (classIntersectionNumber K X (system P 1 0) R : ℝ) +
    ∑ i, w i * classIntersectionNumber K X (system P 0 (Pi.single i 1)) R

def Nef (w : ι → ℝ) : Prop :=
  ∀ (I : X.IdealSheafData) (c : I.IsEffectiveCartier), 0 ≤ along K P (divisor c) w

def EmptyTests (w : ι → ℝ) : Prop :=
  ∀ M : ℕ, ∃ t ≥ M, betti K (system P t (outward w t)) 0 = 0

end
end EPI.Incidence.Coble.GeometricNef
