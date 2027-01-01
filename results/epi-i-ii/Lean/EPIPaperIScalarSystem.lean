import EPIPaperIScalarWeightedProjection
import EPIEllipticScalarCounts

/-! Both degrees use one affine frame, one residue and the same elementary modification. -/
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
variable [IsIntegral X] [QuasiSeparatedSpace X] {u r : ℕ → ℕ}


def slope : K := PowerSeries.constantCoeff (B.factorAt t b p f true)

def system (m : ℕ) (u : ℕ → ℕ) :
    scalarSections d.toInvertibleSheaf.dual M L m →ₗ[K] (EPI.Elliptic.Index m (lengths m u) → K) :=
  jets u (PowerSeries.C (slope t B b d p f)) (scalarRead t B b p m)

include w in
omit [IsIntegral X] in
theorem system_mem (k : Monotone u) (x : sections K j q I u m L.obj) :
    projections h f K m L x.val ∈ ker (system t B b d p f m u) :=
  (mem_jets _ _ _ _).mpr (projected_tests h t B b d p f w k x)

include w b p in
theorem projected_mono (m : ℕ) :
    Function.Injective (projections h f K m L) := by
  have : Mono (j ≫ f) := by rw [w];exact (ExtRow.pointRow d).short.mono_f
  exact projections_injective h f t B b p this m

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
