import EPIPaperIOriginalX0PulledSectionNaturality
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! Descend sections through the actual pullback unit, using a basis of
the original plane. The identity of global sections is a conclusion, not
a hypothesis. The on-basis condition is still a genuine local input. -/
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalTwistPullbackBasisDescent

open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalX0PulledSectionNaturality

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_twist_pullbackUnit_isIso_from_basis
    {K : Type u} [Field K] {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (D : ℕ)
    {ι : Type v} (U : ι → (originalPlane K).Opens)
    (hBasis : Opens.IsBasis (Set.range U))
    (hLocal : ∀ i, Function.Bijective (pullAt π D (U i))) :
    IsIso ((pullbackPushforwardAdjunction π).unit.app (twist (K := K) D)) := by
  let X := originalPlane K
  let L := twist (K := K) D
  let M := (pushforward π).obj (pulledTwist π D)
  let η : L ⟶ M := (pullbackPushforwardAdjunction π).unit.app L
  let F : TopCat.Sheaf Ab X := ⟨L.presheaf, L.isSheaf⟩
  let G : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  let f : F ⟶ G := ⟨η.mapPresheaf⟩
  let _ : IsIso f := TopCat.Sheaf.isIso_iff_isIso_basis (φ := f) hBasis fun i => by
    change IsIso (η.app (U i))
    exact (ConcreteCategory.isIso_iff_bijective _).2 (hLocal i)
  let _ : IsIso ((Scheme.Modules.toPresheaf X).map η) :=
    Functor.map_isIso (TopCat.Sheaf.forget Ab X) f
  exact isIso_of_reflects_iso η (Scheme.Modules.toPresheaf X)

theorem original_pullAtTop_bijective_from_basis
    {K : Type u} [Field K] {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (D : ℕ)
    {ι : Type v} (U : ι → (originalPlane K).Opens)
    (hBasis : Opens.IsBasis (Set.range U))
    (hLocal : ∀ i, Function.Bijective (pullAt π D (U i))) :
    Function.Bijective (pullAtTop π D) := by
  let X := originalPlane K
  let L := twist (K := K) D
  let M := pulledTwist π D
  let T : X.Opens := ⊤
  let V := π ⁻¹ᵁ T
  let η := (pullbackPushforwardAdjunction π).unit.app L
  let _ : IsIso η := original_twist_pullbackUnit_isIso_from_basis π D U hBasis hLocal
  have hη : Function.Bijective (pullAt π D T) :=
    ConcreteCategory.bijective_of_isIso (η.app T)
  have htop : (⊤ : Y.Opens) = V := (Scheme.Hom.preimage_top π).symm
  let j : (⊤ : Y.Opens) ⟶ V := eqToHom htop
  let _ : IsIso j := (inferInstance : IsIso (eqToHom htop))
  have hj : Function.Bijective (M.presheaf.map j.op) :=
    ConcreteCategory.bijective_of_isIso (M.presheaf.map j.op)
  have hg : pullAtTop π D = fun s => M.presheaf.map j.op (pullAt π D T s) := by
    funext s
    let r : (⊤ : Y.Opens) ⟶ V := homOfLE htop.le
    change M.presheaf.map r.op (pullAt π D T s) = _
    rw [Subsingleton.elim r j]
  rw [hg]
  exact hj.comp hη

end EPIPaperI.OriginalTwistPullbackBasisDescent
