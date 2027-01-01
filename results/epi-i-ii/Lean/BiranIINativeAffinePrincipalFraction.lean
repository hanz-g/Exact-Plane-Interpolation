import BiranIIAffinePrincipalFractionClear
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Embed each literal native principal coefficient ring of one affine
scheme into that same affine ring's fraction field. These embeddings
commute with the actual section restriction arrows. -/
open AlgebraicGeometry CategoryTheory Opposite
open BiranII.AffinePrincipalFractionClear
open scoped AlgebraicGeometry

namespace BiranII.NativeAffinePrincipalFraction
universe u
set_option autoImplicit false
noncomputable section

def nativeAffinePrincipalFraction
    {X : Scheme.{u}} (U : X.Opens) [IsDomain Γ(X,U)] (hU : IsAffineOpen U)
    (a : Γ(X,U)) (ha : a ≠ 0) :
    Γ(X,X.basicOpen a) →ₐ[Γ(X,U)] FractionRing Γ(X,U) := by
  let _ : IsLocalization.Away a Γ(X,X.basicOpen a) := hU.isLocalization_basicOpen a
  exact principalFractionMap (FractionRing Γ(X,U)) a ha Γ(X,X.basicOpen a)

private def nativePrincipalAlgebraRestriction
    {X : Scheme.{u}} (U : X.Opens) {a b : Γ(X,U)}
    (h : X.basicOpen b ≤ X.basicOpen a) :
    Γ(X,X.basicOpen a) →ₐ[Γ(X,U)] Γ(X,X.basicOpen b) :=
  { toRingHom := (X.presheaf.map (homOfLE h).op).hom
    commutes' := fun x => by
      change X.presheaf.map (homOfLE h).op
        (X.presheaf.map (homOfLE (X.basicOpen_le a)).op x) =
        X.presheaf.map (homOfLE (X.basicOpen_le b)).op x
      have hj : (homOfLE (X.basicOpen_le a)).op ≫ (homOfLE h).op =
          (homOfLE (X.basicOpen_le b)).op := Subsingleton.elim _ _
      exact (ConcreteCategory.congr_hom
        (X.presheaf.map_comp (homOfLE (X.basicOpen_le a)).op (homOfLE h).op) x).symm.trans
          (congrArg (fun q : op U ⟶ op (X.basicOpen b) => X.presheaf.map q x) hj) }

theorem native_affine_principal_fraction_restriction
    {X : Scheme.{u}} (U : X.Opens) [IsDomain Γ(X,U)] (hU : IsAffineOpen U)
    (a b : Γ(X,U)) (ha : a ≠ 0) (hb : b ≠ 0) (h : X.basicOpen b ≤ X.basicOpen a)
    (x : Γ(X,X.basicOpen a)) :
    nativeAffinePrincipalFraction U hU b hb (X.presheaf.map (homOfLE h).op x) =
      nativeAffinePrincipalFraction U hU a ha x := by
  let F := nativeAffinePrincipalFraction U hU a ha
  let G := (nativeAffinePrincipalFraction U hU b hb).comp (nativePrincipalAlgebraRestriction U h)
  let _ : IsLocalization.Away a Γ(X,X.basicOpen a) := hU.isLocalization_basicOpen a
  have hFG : G = F := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro r
    exact (G.commutes r).trans (F.commutes r).symm
  exact AlgHom.congr_fun hFG x

theorem native_affine_principal_fraction_injective
    {X : Scheme.{u}} (U : X.Opens) [IsDomain Γ(X,U)] (hU : IsAffineOpen U)
    (a : Γ(X,U)) (ha : a ≠ 0) :
    Function.Injective (nativeAffinePrincipalFraction U hU a ha) := by
  let _ : IsLocalization.Away a Γ(X,X.basicOpen a) := hU.isLocalization_basicOpen a
  let hS : Submonoid.powers a ≤ nonZeroDivisors Γ(X,U) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors ha
  change Function.Injective (Localization.mapToFractionRing _ _ _ hS)
  exact (IsLocalization.lift_injective_iff _).2
    (fun x y => ⟨fun h => congrArg _ (IsLocalization.injective _ hS h),
      fun h => congrArg _ (IsFractionRing.injective Γ(X,U) (FractionRing Γ(X,U)) h)⟩)

end
end BiranII.NativeAffinePrincipalFraction
