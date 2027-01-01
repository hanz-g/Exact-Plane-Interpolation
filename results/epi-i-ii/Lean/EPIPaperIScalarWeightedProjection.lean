import EPIPaperIScalarTraceZero
import EPIEllipticScalarArcFlag

/-! Scalar weighted conditions on the original trace, using only the residue of the second entry. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V W T D : X.Modules} {U O : X.Opens} {m : ℕ}
variable {M L P : InvertibleSheaf X}

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar (pair pair_change pair_smul pair_add map_pair)
variable {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}
variable {C A : Chart j q L.obj}

variable [V.IsQuasicoherent] (h : (ShortComplex.mk j q z).ShortExact)
    (g : V ⟶ P.obj)

variable {K S : Type u} [Field K] [Field S] [Algebra K S] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData}

attribute [local instance] openAlgebra
variable (t : Branch.AtTrace (K:=K) I S) (B : Chart j q L.obj)
    (b : t.g (IsLocalRing.closedPoint (PowerSeries S)) ∈ B.domain)
    (d : I.IsEffectiveCartier)
    (p : LineFrame d.toInvertibleSheaf.dual.obj B.domain)
    (f : V ⟶ d.toInvertibleSheaf.dual.obj)
    (w : j ≫ f = (ExtRow.pointRow d).i)


open EPI.Elliptic.Scalar (test test_tuple test_residue)
open PowerSeries (constantCoeff)

include w in
theorem projected_tests [QuasiSeparatedSpace X] {u : ℕ → ℕ} (k : Monotone u)
    (x : sections K j q I u m L.obj) :
    test PowerSeries.X (PowerSeries.C (constantCoeff (B.factorAt t b p f true))) u
      (scalarRead t B b p m (projections h f K m L x.val)) := by
  rw [scalar_read_project,← test_residue k]
  exact test_tuple (factor_trace t B b d p f w) _ _ (germRows_order t B b x)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
