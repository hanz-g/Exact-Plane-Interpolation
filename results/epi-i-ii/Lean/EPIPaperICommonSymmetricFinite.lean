import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import EPIPaperICommonReadSmoothing

/-! The binary frames give finite presentation and hence finite-dimensional weighted sections on any proper curve. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj} {z : j ≫ π = 0}
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal FastCurve EPIOneMarkedRees EPI.PolynomialJet
open EPIShared.ActualAtSitesMatrix BiranII Bridge Smoothing Seam MarkedSlice
open CentralJets PlaneBlowup
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K} {D A : Div}
variable {Y : Actual v A f} {σ : TestRow A → K} {q p a c : ℕ} {I : X.IdealSheafData}
variable [X.Over (Spec (CommRingCat.of K))] [V.IsQuasicoherent]
variable (a₀ : (ShortComplex.mk j π z).ShortExact) (E : Atlas j π L.obj I Y D s σ)



include a₀ in
theorem finite_twist (L : InvertibleSheaf X) (m : ℕ) :
    (symPow V m ⊗ L.obj).IsFiniteType := by
  apply isFiniteType_of_forall_exists_finite_sections
  intro x
  obtain ⟨U,⟨B,rfl⟩,t,_⟩ := Opens.isBasis_iff_nbhd.mp (cover a₀ L)
    (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨_,B.affine,t,Module.Finite.equiv (localForm B.affine B.pair B.twist m)⟩

variable [IsProper (X ↘ Spec (.of K))]

include a₀ in
theorem finite_globals (L : InvertibleSheaf X) (m : ℕ) :
    Module.Finite K Γ(symPow V m ⊗ L.obj,⊤) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have := finite_twist a₀ L m
  have t := (isPseudoCoherent_iff_isFiniteType (symPow V m ⊗ L.obj)).mpr this
  have := t.isFinitePresentation
  have := finite_cohomology_of_isProper K (symPow V m ⊗ L.obj) 0
  exact Module.Finite.equiv (cohomologyZeroBaseLinearEquiv K X _)

include a₀ in
theorem finite_weighted (L : InvertibleSheaf X) (I : X.IdealSheafData) (u : ℕ → ℕ)
    (m : ℕ) : Module.Finite K (sections K j π I u m L.obj) := by
  have := finite_globals (K:=K) a₀ L m
  infer_instance

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
