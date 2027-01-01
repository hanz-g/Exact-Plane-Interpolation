import EPIPaperICommonNefScaleTen

/-! The geometric equal ray is equivalent to cofinal empty generic tests at a simultaneous minimum. -/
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

open EPI.Ten.Nagata


theorem nagata_necessary (h : (Real.sqrt 10,fun _ => 1) ∈ cone K (ten i)) :
    Cofinal :=
  tests_of_real_nef ((nagata_iff_signed i).mp h)

theorem geometric_nagata_iff (g : EPI.Ten.VeryGeneral v) :
    (Real.sqrt 10,fun _ => 1) ∈ cone K (ten g.inj) ↔ Cofinal :=
  (nagata_iff_signed g.inj).trans (real_nef_iff g)

theorem nagata_of_cone (h : ExactCone K (ten i) U) (p : equal ∈ closure U) :
    (Real.sqrt 10,fun _ => 1) ∈ cone K (ten i) := by
  have a := (ten_proposition_9_2 i).2 U h equal p
  have g : 0 < Real.sqrt 10 := by positivity
  simpa only [equal,mul_inv_cancel₀ g.ne'] using (scaled K (ten i) g equal).mpr a

theorem cofinal_of_one_cone (h : ExactCone K (ten i) U) (p : equal ∈ closure U) :
    Cofinal :=
  nagata_necessary i (nagata_of_cone i h p)

theorem nagata_of_asymptotic (g : EPI.Ten.VeryGeneral v) (M : ℕ)
    (a : ∀ m ≥ M, ∀ d : ℕ, genericDim (EPI.TenSmall.orders m) (d+1) = (EPI.Sextic.χ d m).toNat) :
    (Real.sqrt 10,fun _ => 1) ∈ cone K (ten g.inj) :=
  (geometric_nagata_iff g).mpr (cofinal_of_asymptotic M a)

end
end EPI.Incidence.Coble.GeometricNef
