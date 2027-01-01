import EPIPaperIScalarFibreMap
import EPIPaperIScalarTraceResidue

/-! The antidiagonal coefficient is already a unit at the closed point whenever the induced map to the skyscraper is nonzero. -/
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

variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData}

attribute [local instance] openAlgebra
variable (t : Branch.AtTrace (K:=K) I K) (B : Chart j q L.obj)
    (b : t.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ B.domain)
    (d : I.IsEffectiveCartier)
    (p : LineFrame d.toInvertibleSheaf.dual.obj B.domain)
    (f : V ⟶ d.toInvertibleSheaf.dual.obj)
    (w : j ≫ f = (ExtRow.pointRow d).i)

open EPI.Elliptic EPI.Elliptic.Scalar LinearMap Module

variable [IsSeparated (X ↘ Spec (.of K))] [QuasiSeparatedSpace X]


omit [V.IsQuasicoherent] in
theorem slope_ne (r : Branch.RationalSection K I) (u : M.obj ⟶ ExtRow.pointQuotient d)
    (n : u ≠ 0) (k : f ≫ (ExtRow.pointRow d).p = q ≫ u) : slope t B b d p f ≠ 0 := by
  intro l
  have o := t.support r b
  have e : p.valueOf f (B.pair true) ∈ I.ideal ⟨B.domain,B.affine⟩ := by
    rw [r.kernel o B.affine,RingHom.mem_ker]
    exact (t.residue_value r b o B.affine _).symm.trans l
  apply n
  apply fibre_test d B.affine o (B.upper (M:=M)) u p.section₀ e
  rw [← B.upper_eq]
  refine (congrArg (fun g : V ⟶ ExtRow.pointQuotient d =>
    g.app B.domain (B.pair true)) k.symm).trans ?_
  exact congrArg ((ExtRow.pointRow d).p.app B.domain) (p.valueOf_eq f (B.pair true))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
