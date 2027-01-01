import EPINativeScalarGaloisPrimeOrder
import EPINativeScalarGaloisAffineCoordinateAction

/-! Actual equal orders of the finite Galois orbit at every
original reduced scalar prime of the SAME scalar-extended surface.
The finite coefficient action is the actual Cartesian automorphism
fixing the original prime, read in the retained affine coordinates;
there is no assumed factor-order invariance. -/
namespace EPI.NativeOriginalGaloisOrbitPrimeOrder
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry MvPolynomial
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_same_original_galois_orbit_prime_order
    {k F E : Type u} [Field k] [IsAlgClosed k] [Field F] [Field E]
    [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
    {P P' X X' : Scheme.{u}} [IsIntegral P'] [IsIntegral X] [IsIntegral X']
    [IsLocallyNoetherian X] [IsLocallyNoetherian X']
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ x : X', UniqueFactorizationMonoid (X'.presheaf.stalk x)]
    [P.Over (Spec (CommRingCat.of k))] [P'.Over (Spec (CommRingCat.of E))]
    [X.Over (Spec (CommRingCat.of k))] [X'.Over (Spec (CommRingCat.of E))]
    (ρ : P' ⟶ P) (g : X' ⟶ X)
    (HP : IsPullback ρ (P' ↘ Spec (CommRingCat.of E)) (P ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k E))))
    (HX : IsPullback g (X' ↘ Spec (CommRingCat.of E)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k E))))
    (β : X ⟶ P) (β' : X' ⟶ P') [IsDominant β']
    (hβ : g ≫ β = β' ≫ ρ)
    (hβGround : β' ≫ (P' ↘ Spec (CommRingCat.of E)) = (X' ↘ Spec (CommRingCat.of E)))
    (j : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ P)
    (j' : Spec (CommRingCat.of (MvPolynomial (Fin 2) E)) ⟶ P')
    [IsOpenImmersion j'] [IsDominant j']
    (hj' : j' ≫ (P' ↘ Spec (CommRingCat.of E)) =
      Spec.map (CommRingCat.ofHom (algebraMap E (MvPolynomial (Fin 2) E))))
    (hChart : j' ≫ ρ = Spec.map
      (CommRingCat.ofHom (MvPolynomial.map (algebraMap k E))) ≫ j)
    (e : X'.functionField ≃ₐ[E] FractionRing (MvPolynomial (Fin 2) E))
    (hRead : ∀ r : P'.functionField, e (β'.functionFieldMap r) =
      (j'.functionFieldAlgEquivOfIsOpenImmersion hj' (FractionRing (MvPolynomial (Fin 2) E))) r)
    (w : MvPolynomial (Fin 2) E) (S : Finset (MvPolynomial (Fin 2) E))
    (hOrbit : ∀ q, q ∈ S ↔ ∃ σ : E ≃ₐ[F] E,
      MvPolynomial.map σ.toAlgHom.toRingHom w = q) :
    ∀ (η : CodimensionOnePoint X) (ξ : CodimensionOnePoint X'),
      g (ξ : X') = (η : X) →
      ∀ q ∈ S,
        X'.ord (e.symm (algebraMap (MvPolynomial (Fin 2) E)
          (FractionRing (MvPolynomial (Fin 2) E)) q)) (ξ : X') =
        X'.ord (e.symm (algebraMap (MvPolynomial (Fin 2) E)
          (FractionRing (MvPolynomial (Fin 2) E)) w)) (ξ : X') := by
  intro η ξ hξ q hq
  obtain ⟨σ,hσ⟩ := (hOrbit q).mp hq
  let τ : E ≃ₐ[k] E := σ.restrictScalars k
  have hMap : MvPolynomial.map τ.toRingHom w = q := hσ
  obtain ⟨a,hProj,hGround,hInv⟩ :=
    NativeScalarGaloisPrimeOrder.actual_native_scalar_galois_prime_order
      (X ↘ Spec (CommRingCat.of k)) (X' ↘ Spec (CommRingCat.of E)) g HX τ
  let f (t : MvPolynomial (Fin 2) E) : X'.functionField :=
    e.symm (algebraMap (MvPolynomial (Fin 2) E) (FractionRing (MvPolynomial (Fin 2) E)) t)
  have hAction : a.hom.functionFieldMap (f w) = f (MvPolynomial.map τ.toRingHom w) :=
    NativeScalarGaloisAffineCoordinateAction.actual_native_scalar_galois_affine_coordinate_action
      ρ g HP β β' hβ hβGround j j' hj' hChart e hRead τ a hProj hGround w
  have hReadback : a.hom.functionFieldMap (f w) = f q :=
    hAction.trans (congrArg f hMap)
  calc
    _ = X'.ord (a.hom.functionFieldMap (f w)) (ξ : X') :=
      congrArg (fun a : X'.functionField => X'.ord a (ξ : X')) hReadback.symm
    _ = _ := (hInv η ξ hξ).2 (f w)

end
end EPI.NativeOriginalGaloisOrbitPrimeOrder
