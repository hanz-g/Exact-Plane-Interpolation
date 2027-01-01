import EPIPaperICommonNefDivisorMap

/-! The lattice accounts for the entire Picard group, with no genericity needed. -/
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



def weilClass (i : Function.Injective v) :
    SchemeWeilDivisor (general v) →+ Additive (LineBundleClass (general v)) := by
  have : AlgebraicGeometry.IsNoetherian (general v) := noetherian_ten v
  have : IsIntegral (general v) := integral (separate i)
  have : ∀ x : general v, UniqueFactorizationMonoid ((general v).presheaf.stalk x) :=
    factorial_ten i
  exact weilToLineBundleClassHom (general v)

theorem vectorSum_class [Infinite K] (D : SchemeWeilDivisor (general v)) :
    markedPic i (vectorSum i D) = weilClass i D := by
  have : AlgebraicGeometry.IsNoetherian (general v) := noetherian_ten v
  have : IsIntegral (general v) := integral (separate i)
  have : ∀ x : general v, UniqueFactorizationMonoid ((general v).presheaf.stalk x) :=
    factorial_ten i
  change _ = weilToLineBundleClassHom (general v) D
  conv_rhs => rw [← D.sum_single]
  rw [vectorSum,map_sum,Finsupp.sum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_zsmul,weilToLineBundleClassHom_single]
  exact congrArg (D x • ·) (congrArg Additive.ofMul (prime_class i x).choose_spec.2.2.symm)

theorem markedPic_surjective [Infinite K] : Function.Surjective (markedPic i) := by
  have : AlgebraicGeometry.IsNoetherian (general v) := noetherian_ten v
  have : IsIntegral (general v) := integral (separate i)
  have : ∀ x : general v, UniqueFactorizationMonoid ((general v).presheaf.stalk x) :=
    factorial_ten i
  intro c
  obtain ⟨D,e⟩ := weilToLineBundleClassHom_surjective (X:=general v) c
  exact ⟨vectorSum i D,(vectorSum_class i D).trans e⟩

def picard [Infinite K] : Div ≃+ Additive (LineBundleClass (general v)) :=
  AddEquiv.ofBijective (markedPic i) ⟨markedPic_injective i,markedPic_surjective i⟩

theorem signed_surjective [Infinite K] : Function.Surjective (signed i) := by
  intro L
  obtain ⟨D,e⟩ := markedPic_surjective i (Additive.ofMul L)
  exact ⟨D,congrArg Additive.toMul e⟩

end
end EPI.Incidence.Coble.GeometricNef
