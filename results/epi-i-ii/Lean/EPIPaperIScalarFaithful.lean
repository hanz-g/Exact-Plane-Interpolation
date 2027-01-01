import EPIPaperIScalarEvaluate

/-! The simultaneous scalar map is faithful. Its evaluation remains faithful after restriction to a single dense formal arc. -/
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
    (p : LineFrame P.obj B.domain)


omit [V.IsQuasicoherent] in
theorem factor_ne [QuasiSeparatedSpace X] (v : Mono (j ≫ g)) :
    B.factorAt t b p g false ≠ 0 := by
  have : Nonempty B.domain := ⟨⟨_,b⟩⟩
  exact (map_ne_zero_iff (t.read b) (t.injective b)).mpr (first_nonzero g v B p)

theorem projected_germs_injective [IsIntegral X] [QuasiSeparatedSpace X]
    (v : Mono (j ≫ g)) (m : ℕ) :
    Function.Injective ((scalarRead t B b p m).comp (projections h g K m L)) := by
  intro x y k
  rw [LinearMap.comp_apply,LinearMap.comp_apply,scalar_read_project,scalar_read_project] at k
  exact germRows_injective t B b h m
    (EPI.Elliptic.Scalar.tuple_injective (factor_ne g t B b p v) _ k)

include t b p in
theorem projections_injective [IsIntegral X] [QuasiSeparatedSpace X]
    (v : Mono (j ≫ g)) (m : ℕ) :
    Function.Injective (projections h g K m L) :=
  fun _ _ k => projected_germs_injective h g t B b p v m
    (congrArg (scalarRead t B b p m) k)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
