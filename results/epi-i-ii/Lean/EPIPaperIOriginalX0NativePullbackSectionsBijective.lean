import EPIPaperIOriginalX0PulledFrameSubopen

/-! On the actual X₀ chart, invert the section component of the original
pullback adjunction unit using the very same positive frame at source and
target. Only the actual comparison on structure sections is an input. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0NativePullbackSectionsBijective

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame (x₀Frame)
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalX0PulledFrameSubopen (actual_pulledFrame_smul_bijective)
open EPIPaperI.OriginalX0BaseFrameIso (coefficientLin_bijective)
open EPIPaperI.OriginalX0BaseFrameCoefficient (coefficientLin coefficientLin_frame)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_pullAt_bijective_on_X₀_subopen
    {K : Type u} [Field K] {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (D : ℕ)
    (U : (originalPlane K).Opens) (hU : U ≤ originalOpen K)
    (hπ : IsIso (π.app U)) : Function.Bijective (pullAt π D U) := by
  let V := π ⁻¹ᵁ U
  let A := twist (K := K) D
  let M := pulledTwist π D
  let j : U ⟶ originalOpen K := homOfLE hU
  let i : V ⟶ chartPreimage π := homOfLE (π.preimage_mono hU)
  let s₀ : Γ(A, U) := A.presheaf.map j.op (x₀Frame K D)
  let s₁ : Γ(M, V) := M.presheaf.map i.op (pulledX₀Frame π D)
  let C := coefficientLin K D hU
  have hC : Function.Injective C := (coefficientLin_bijective K D hU).1
  have hEval (z : Γ(originalPlane K, U)) : C (z • s₀) = z :=
    (C.map_smul z s₀).trans
      ((congrArg (fun w : Γ(originalPlane K, U) => z • w)
        (coefficientLin_frame K D hU)).trans (mul_one z))
  have hBase : Function.Surjective (fun z : Γ(originalPlane K, U) => z • s₀) :=
    fun s => ⟨C s, hC (hEval (C s))⟩
  have hUpper : Function.Bijective (fun z : Γ(Y, V) => z • s₁) :=
    actual_pulledFrame_smul_bijective π D V (π.preimage_mono hU)
  have hFrame : pullAt π D U s₀ = s₁ :=
    (((pullbackPushforwardAdjunction π).unit.app A).mapPresheaf.naturality_apply j.op
      (x₀Frame K D))
  have hScalar (z : Γ(originalPlane K, U)) :
      pullAt π D U (z • s₀) = (π.app U).hom z • s₁ :=
    (pullAt_smul π D U z s₀).trans
      (congrArg (fun s : Γ(M, V) => (π.app U).hom z • s) hFrame)
  let _ : IsIso (π.app U) := hπ
  have hRing : Function.Bijective (π.app U).hom :=
    ConcreteCategory.bijective_of_isIso (π.app U)
  constructor
  · intro s t hst
    obtain ⟨a, ha⟩ := hBase s
    obtain ⟨b, hb⟩ := hBase t
    have hMul : (π.app U).hom a • s₁ = (π.app U).hom b • s₁ :=
      (hScalar a).symm.trans ((congrArg (pullAt π D U) ha).trans
        (hst.trans ((congrArg (pullAt π D U) hb).symm.trans (hScalar b))))
    exact ha.symm.trans ((congrArg (fun x : Γ(originalPlane K, U) => x • s₀)
      (hRing.1 (hUpper.1 hMul))).trans hb)
  · intro t
    obtain ⟨b, hb⟩ := hUpper.2 t
    obtain ⟨a, ha⟩ := hRing.2 b
    exact ⟨a • s₀, (hScalar a).trans
      ((congrArg (fun z : Γ(Y,V) => z • s₁) ha).trans hb)⟩

end EPIPaperI.OriginalX0NativePullbackSectionsBijective
