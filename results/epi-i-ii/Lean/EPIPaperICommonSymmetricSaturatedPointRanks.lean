import EPIPaperICommonSymmetricSaturatedCancel

/-! Both numerical tests on actual sections suffice for a fixed pole space before varying the distinguished line -/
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
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

open Branch EPI.MovingZero
open scoped Polynomial
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {I I₀ : X.IdealSheafData} {u₀ : ℕ → ℕ}
variable (τ : AtTrace (K:=K) I₀ K)
  (hQ : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
  (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame L.obj U)
attribute [local instance] openAlgebra

open EPIPaperI.ActualInitialWeightIdeals Module
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)
variable [IsProper (X ↘ Spec (.of K))]


theorem native_finite (a : (ShortComplex.mk j q z).ShortExact)
    (I : X.IdealSheafData) (u₀ : ℕ → ℕ) (m : ℕ) :
    FiniteDimensional K ((actualSaturatedWeightedSections (K:=K) j q I u₀ m L.obj).map
      (actualNativeFormalBinary τ hQ h b l m)) := by
  let F := symPow V m ⊗ L.obj
  let E : FiniteLocallyFreeSheaf X := ⟨F,actual_saturated_symmetric_twist_finiteLocallyFree a L m⟩
  have : F.IsFinitePresentation := E.property.2
  have : F.IsQuasicoherent := E.obj.isQuasicoherent_of_isFiniteLocallyFree E.property
  have := finite_cohomology_of_isProper K F 0
  have : Module.Finite K Γ(F,⊤) := Module.Finite.equiv (cohomologyZeroBaseLinearEquiv K X F)
  infer_instance

theorem native_bounds (P : RationalSection K I)
    (base : (centre K ≫ τ.g) ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (off : (centre K ≫ τ.g) (IsLocalRing.closedPoint K) ∉ I.support)
    (c : ((centre K ≫ τ.g).ker).IsEffectiveCartier) (e : LineFrame (withPole c).obj U)
    {j₀ : (withPole c).obj ⟶ V} {z₀ : j₀ ≫ q = 0} (a : (ShortComplex.mk j₀ q z₀).ShortExact)
    (p₀ q₀ a₀ c₀ d : ℕ)
    (lower : weighted j₀ q I (order q₀ p₀ a₀ c₀) (a₀-1) L.obj = ⊥)
    (upper : finrank K (actualSaturatedWeightedSections (K:=K) j₀ q I
      (order q₀ p₀ a₀ c₀) (a₀-1) ((withPole c).obj ⊗ L.obj)) + d ≤ a₀) :
    let Z := (actualSaturatedWeightedSections (K:=K) j₀ q I (order q₀ p₀ a₀ c₀)
      (a₀-1) ((withPole c).obj ⊗ L.obj)).map
      (actualNativeFormalBinary τ hQ h b (Lift.together e l) (a₀-1))
    FiniteDimensional K Z ∧ finrank K Z + d ≤ a₀ ∧ Binary.Detects Z := by
  let R : RationalSection K ((centre K ≫ τ.g).ker) := ⟨_,base,rfl⟩
  have avoids := R.contains (U:=I.support.compl) off
  have inP : P.x (IsLocalRing.closedPoint K) ∈ I.support := by
    have k : (I.support : Set X) = closure (Set.range P.x) :=
      (congrArg (fun N : X.IdealSheafData => (N.support : Set X)) P.cut).trans P.x.support_ker
    exact k.ge (subset_closure (Set.mem_range_self _))
  have w : P.x (IsLocalRing.closedPoint K) ∈ ((centre K ≫ τ.g).ker).support.compl :=
    fun r => avoids r inP
  obtain ⟨_,⟨i,rfl⟩,hi,le⟩ := Opens.isBasis_iff_nbhd.mp (saturated_cover a (withPole c ⊗ L)) w
  have y : (((centre K ≫ τ.g).ker).support : Set X) ⊆ U := R.contains (w:=IsLocalRing.closedPoint K)
    (show τ.g ((centre K) (IsLocalRing.closedPoint K)) ∈ U by rw [centre_image];exact hQ)
  obtain ⟨d₁,d₂,d₃⟩ := actual_native_predecessor_pole_envelope a (withPole c ⊗ L) τ hQ
    i.affine i.good i.twist (P.contains hi) le h b (Lift.together e l) y p₀ q₀ a₀ c₀ d
    (pole_vanishing c lower) upper
  exact ⟨d₁,d₂,(Binary.regular_iff _).mp d₃⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
