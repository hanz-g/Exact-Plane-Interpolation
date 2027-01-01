import EPIPaperIActualPlaneChartZeroTwistFrameCore

/-! Thin original X₀ pullback section provider for actual old dense restriction. The original
declarations below are kept byte for byte; unrelated closed unit and homogeneous coefficient
endpoints from the wider file are deliberately not imported or restated by this isolated
compatibility module. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0PulledSectionNaturality

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K)

abbrev twist (d : ℕ) := Proj.twistingSheaf (grade K) (d : ℤ)
abbrev pulledTwist (d : ℕ) := (pullback π).obj (twist (K := K) d)
abbrev chartPreimage := π ⁻¹ᵁ originalOpen K

/-- On the actual full preimage, use the section component of the native
adjunction unit, with no auxiliary isomorphic model. -/
def pullAt (d : ℕ) (U : (originalPlane K).Opens)
    (s : Γ(twist (K := K) d, U)) : Γ(pulledTwist π d, π ⁻¹ᵁ U) :=
  ((pullbackPushforwardAdjunction π).unit.app (twist (K := K) d)).app U s

/-- Pushforward restricts scalars along exactly the original `π.app U`. -/
theorem pullAt_smul (d : ℕ) (U : (originalPlane K).Opens)
    (a : Γ(originalPlane K, U)) (s : Γ(twist (K := K) d, U)) :
    pullAt π d U (a • s) = (π.app U).hom a • pullAt π d U s := by
  exact ((pullbackPushforwardAdjunction π).unit.app (twist (K := K) d)).app_smul a s

private theorem top_le_preimage_top : (⊤ : Y.Opens) ≤ π ⁻¹ᵁ (⊤ : (originalPlane K).Opens) := by
  rw [Scheme.Hom.preimage_top]

/-- The true pulled global section, transporting π⁻¹(top) to top. -/
def pullAtTop (d : ℕ) (s : Γ(twist (K := K) d, (⊤ : (originalPlane K).Opens))) :
    Γ(pulledTwist π d, (⊤ : Y.Opens)) :=
  (pulledTwist π d).presheaf.map (homOfLE (top_le_preimage_top π)).op (pullAt π d ⊤ s)

/-- Restriction of that same pulled global section commutes with the original
X₀ restriction, through the actual two preimage opens. -/
theorem pullAtTop_restrict₀ (d : ℕ)
    (s : Γ(twist (K := K) d, (⊤ : (originalPlane K).Opens))) :
    (pulledTwist π d).presheaf.map
      (homOfLE (show chartPreimage π ≤ (⊤ : Y.Opens) from le_top)).op (pullAtTop π d s) =
      pullAt π d (originalOpen K)
        ((twist (K := K) d).presheaf.map
          (homOfLE (show originalOpen K ≤ (⊤ : (originalPlane K).Opens) from le_top)).op s) := by
  let L := twist (K := K) d
  let M := pulledTwist π d
  let U := originalOpen K
  let W := chartPreimage π
  let V := π ⁻¹ᵁ (⊤ : (originalPlane K).Opens)
  let j : U ⟶ (⊤ : (originalPlane K).Opens) := homOfLE le_top
  let i : W ⟶ V := homOfLE (π.preimage_mono j.le)
  let a : (⊤ : Y.Opens) ⟶ V := homOfLE (top_le_preimage_top π)
  let b : W ⟶ (⊤ : Y.Opens) := homOfLE le_top
  let η := (pullbackPushforwardAdjunction π).unit.app L
  let t : Γ(M, V) := pullAt π d ⊤ s
  have hn : M.presheaf.map i.op t = pullAt π d U (L.presheaf.map j.op s) := by
    exact (η.mapPresheaf.naturality_apply j.op s).symm
  have hi : M.presheaf.map a.op ≫ M.presheaf.map b.op = M.presheaf.map i.op :=
    (M.presheaf.map_comp a.op b.op).symm.trans
      (congrArg M.presheaf.map (Subsingleton.elim (a.op ≫ b.op) i.op))
  change M.presheaf.map b.op (M.presheaf.map a.op t) = _
  exact (ConcreteCategory.comp_apply (M.presheaf.map a.op) (M.presheaf.map b.op) t).symm.trans
    ((congrArg (fun f : Γ(M, V) ⟶ Γ(M, W) => f t) hi).trans hn)

/-- The same actual positive X₀ frame section after the original pullback.
This definition does not by itself claim a basis/isomorphism. -/
def pulledX₀Frame (d : ℕ) : Γ(pulledTwist π d, chartPreimage π) :=
  pullAt π d (originalOpen K) (x₀Frame K d)

end
end EPIPaperI.OriginalX0PulledSectionNaturality
