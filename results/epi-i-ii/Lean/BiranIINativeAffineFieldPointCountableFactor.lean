import BiranIINativeCountableAlgClosedSubfield
import Mathlib.AlgebraicGeometry.AffineScheme

/-! The given actual field-valued point of an actual affine scheme
with countable coordinate ring factors through an actual
countable algebraically closed subfield of the SAME K containing
the supplied countable coefficients. The actual affine
Gamma-Spec equivalence reads the ring hom, codRestrict gives
the literal descended point, and both native morphism and
ring-hom equalities are retained. This is only the coefficient
point factorization, not a geometric scheme descent. -/
namespace BiranII.NativeAffineFieldPointCountableFactor
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_affine_field_point_countable_factor
    {S : Scheme.{u}} [IsAffine S] [Countable Γ(S, ⊤)]
    (K : Type u) [Field K] [IsAlgClosed K]
    (f : Spec (.of K) ⟶ S) (s : Set K) (hs : s.Countable) :
    ∃ (φ : Γ(S, ⊤) ⟶ CommRingCat.of K)
        (k₀ : Subfield K) (hφ : ∀ x : Γ(S, ⊤), φ.hom x ∈ k₀)
        (g : Spec (.of k₀) ⟶ S),
      Countable k₀ ∧ IsAlgClosed k₀ ∧ s ⊆ (k₀ : Set K) ∧
      Function.Injective k₀.subtype ∧
      Spec.map φ = f ≫ S.isoSpec.hom ∧
      k₀.subtype.comp (φ.hom.codRestrict k₀ hφ) = φ.hom ∧
      g = Spec.map (CommRingCat.ofHom (φ.hom.codRestrict k₀ hφ)) ≫ S.isoSpec.inv ∧
      Spec.map (CommRingCat.ofHom k₀.subtype) ≫ g = f := by
  let φ : Γ(S, ⊤) ⟶ CommRingCat.of K := Spec.preimage (f ≫ S.isoSpec.hom)
  have hSpec : Spec.map φ = f ≫ S.isoSpec.hom :=
    Spec.map_preimage (f ≫ S.isoSpec.hom)
  obtain ⟨k₀,hCount,hClosed,hS,hIn,hφ,hFac⟩ :=
    BiranII.NativeCountableAlgClosedSubfield.actual_native_countable_algClosed_subfield
      Γ(S, ⊤) K φ.hom s hs
  let ψ : Γ(S, ⊤) ⟶ CommRingCat.of k₀ :=
    CommRingCat.ofHom (φ.hom.codRestrict k₀ hφ)
  let i : CommRingCat.of k₀ ⟶ CommRingCat.of K := CommRingCat.ofHom k₀.subtype
  have hψ : ψ ≫ i = φ := by
    apply CommRingCat.hom_ext
    change k₀.subtype.comp (φ.hom.codRestrict k₀ hφ) = φ.hom
    exact hFac
  let g : Spec (.of k₀) ⟶ S := Spec.map ψ ≫ S.isoSpec.inv
  refine ⟨φ,k₀,hφ,g,hCount,hClosed,hS,hIn,hSpec,hFac,rfl,?_⟩
  change Spec.map i ≫ g = f
  calc
    _ = (Spec.map i ≫ Spec.map ψ) ≫ S.isoSpec.inv := (Category.assoc _ _ _).symm
    _ = Spec.map (ψ ≫ i) ≫ S.isoSpec.inv := by rw [Spec.map_comp]
    _ = Spec.map φ ≫ S.isoSpec.inv := congrArg
      (fun a : Γ(S, ⊤) ⟶ CommRingCat.of K => Spec.map a ≫ S.isoSpec.inv) hψ
    _ = (f ≫ S.isoSpec.hom) ≫ S.isoSpec.inv := congrArg
      (fun a : Spec (.of K) ⟶ Spec Γ(S, ⊤) => a ≫ S.isoSpec.inv) hSpec
    _ = f := by rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]

end
end BiranII.NativeAffineFieldPointCountableFactor
