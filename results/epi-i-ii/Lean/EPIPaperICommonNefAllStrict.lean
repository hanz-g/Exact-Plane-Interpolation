import EPIPaperICommonNefSumPairing

/-! Strict intersection on integral curves is equivalent to positivity on all nonempty Cartier divisors and all nonzero effective lattice vectors. -/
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
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}

open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

open EPI.Ten.Nagata
variable {A : Div}

variable {d : ℝ} {B : (general v).IdealSheafData}


theorem Strict.full [Infinite K] (t : Strict i d w) (c : B.IsEffectiveCartier) (n : B ≠ ⊤) :
    0 < form K (ten i) (divisor c) (d,w) := by
  obtain ⟨D,p,e,h⟩ := effective_weil i c
  have a : D ≠ 0 := fun l => n (h l)
  rw [← e,form_weil]
  apply Finset.sum_pos _ (Finsupp.support_nonempty_iff.mpr a)
  intro x l
  have r : 0 < D x := lt_of_le_of_ne (p x) (Finsupp.mem_support_iff.mp l).symm
  exact mul_pos (by exact_mod_cast r) (t _ (codim_cartier i x))

theorem Strict.signed [Infinite K] (t : Strict i d w) : StrictlyNef v d w := by
  intro A p n
  obtain ⟨B,c,e⟩ := effective_cartier i p
  have b : B ≠ ⊤ := by
    intro l
    subst B
    apply n
    apply signed_injective i
    rw [← e,divisor,signed_zero]
    exact (congrArg Inv.inv (TauCeti.AlgebraicGeometry.LineBundleClass.mk_toInvertibleSheaf_top
      (X:=general v))).trans inv_one
  have q := t.full i c b
  rwa [e,form_signed] at q

theorem strict_all_real [Infinite K] (d : ℝ) (w : Ten → ℝ) :
    Strict i d w ↔ StrictlyNef v d w :=
  ⟨Strict.signed i,geometric_strict i⟩

end
end EPI.Incidence.Coble.GeometricNef
