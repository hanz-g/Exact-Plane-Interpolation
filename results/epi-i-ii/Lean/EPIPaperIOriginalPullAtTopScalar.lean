import EPIPaperIOriginalX0PulledHomogeneous

/-! Semilinearity of the original actual pullback unit on genuine global
sections, including the canonical transport from π⁻¹(⊤) to ⊤. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalPullAtTopScalar

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalX0PulledSectionNaturality

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_pullAtTop_add
    {K : Type u} [Field K] {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (D : ℕ)
    (s t : Γ(twist (K := K) D, ⊤)) :
    pullAtTop π D (s + t) = pullAtTop π D s + pullAtTop π D t := by
  let L := twist (K := K) D
  let M := pulledTwist π D
  let T : (originalPlane K).Opens := ⊤
  let j : (⊤ : Y.Opens) ⟶ π ⁻¹ᵁ T := homOfLE (Scheme.Hom.preimage_top π).ge
  let f : Γ(M, π ⁻¹ᵁ T) →+ Γ(M, ⊤) := (M.presheaf.map j.op).hom
  let η : Γ(L, T) →+ Γ(M, π ⁻¹ᵁ T) :=
    (((pullbackPushforwardAdjunction π).unit.app L).app T).hom
  change f (η (s + t)) = f (η s) + f (η t)
  exact (congrArg (fun z : Γ(M, π ⁻¹ᵁ T) => f z) (η.map_add s t)).trans
    (f.map_add (η s) (η t))

theorem original_pullAtTop_smul
    {K : Type u} [Field K] {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (D : ℕ)
    (a : Γ(originalPlane K, ⊤)) (s : Γ(twist (K := K) D, ⊤)) :
    pullAtTop π D (a • s) = π.appTop.hom a • pullAtTop π D s := by
  let M := pulledTwist π D
  let T : (originalPlane K).Opens := ⊤
  let j : (⊤ : Y.Opens) ⟶ π ⁻¹ᵁ T := homOfLE (Scheme.Hom.preimage_top π).ge
  let F := M.presheaf.map j.op
  let r := (π.app T).hom a
  let t := pullAt π D T s
  have hMap : π.app T ≫ Y.presheaf.map j.op = π.appTop := π.appLE_eq_app
  have hCoeff : (Y.presheaf.map j.op).hom r = π.appTop.hom a :=
    congrArg (fun g : Γ(originalPlane K, T) ⟶ Γ(Y, ⊤) => g.hom a) hMap
  change F (pullAt π D T (a • s)) = π.appTop.hom a • F t
  exact (congrArg (fun z : Γ(M, π ⁻¹ᵁ T) => F.hom z) (pullAt_smul π D T a s)).trans
    ((M.map_smul j r t).trans (congrArg (fun b : Γ(Y, ⊤) => b • F.hom t) hCoeff))

/-- The actual structural map to the original coefficient field, before
pullback to Y. -/
noncomputable def originalPlaneScalar (K : Type u) [Field K] :
    K →+* Γ(originalPlane K, ⊤) :=
  (Proj.toSpecCoeff (grade K)).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

theorem original_pulledHomogeneous_field_smul
    {K : Type u} [Field K] {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (D : ℕ)
    (a : K) (F : grade K D) :
    pulledHomogeneous π D (a • F : grade K D).val (a • F : grade K D).property =
      ((π.appTop.hom.comp (originalPlaneScalar K)) a) • pulledHomogeneous π D F.val F.property := by
  have h : Proj.toTwistingSheaf (grade K) (rfl : (D : ℤ) = (D : ℤ)) ⊤ (a • F) =
      originalPlaneScalar K a • Proj.toTwistingSheaf (grade K)
        (rfl : (D : ℤ) = (D : ℤ)) ⊤ F :=
    (Proj.toSpecCoeff_appTop_smul_toTwistingSheaf (grade K)
      (rfl : (D : ℤ) = (D : ℤ)) a F).symm
  exact (congrArg (pullAtTop π D) h).trans (original_pullAtTop_smul π D (originalPlaneScalar K a) _)

end EPIPaperI.OriginalPullAtTopScalar
