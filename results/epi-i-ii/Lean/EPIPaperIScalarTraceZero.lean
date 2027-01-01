import EPIPaperIScalarFaithful
import EPIPaperICommonTopIdeal
import EPIEllipticExtensionCartierAuxiliary

/-! The first entry of the elementary modification vanishes at the closed point of any trace arc. -/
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


include w in
omit [V.IsQuasicoherent] in
theorem factor_trace [QuasiSeparatedSpace X] : PowerSeries.X ∣ B.factorAt t b p f false := by
  apply t.trace b B.affine (x:=p.valueOf f (B.pair false))
  rw [← B.good.includes]
  change p.synthesis.symm ((j ≫ f).app B.domain (unitFrame _).section₀) ∈ _
  rw [w,ExtRow.pointRow_section]
  exact ideal_read I B.affine p.synthesis.symm.toLinearMap
    ((d.toInvertibleSheaf.evaluationDualIso.symm ≪≫
      β_ d.toInvertibleSheaf.obj d.toInvertibleSheaf.dual.obj).hom.app B.domain
        (unitFrame _).section₀)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
