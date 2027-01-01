import EPINativeScalarFieldAutomorphism
import EPINativeAffineCoordinateNaturality
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The same Cartesian scalar automorphism of the actual twice
marked surface acts by literal conjugation of the original affine
polynomial coefficients in the retained function-field coordinates.
Both the chart and blowdown action squares follow from the
projective scalar pullback, not from an assumed coordinate action. -/
namespace EPI.NativeScalarGaloisAffineCoordinateAction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry MvPolynomial
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_scalar_galois_affine_coordinate_action
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    {P P' X X' : Scheme.{u}} [IsIntegral P'] [IsIntegral X']
    [P.Over (Spec (CommRingCat.of k))] [P'.Over (Spec (CommRingCat.of L))]
    [X'.Over (Spec (CommRingCat.of L))]
    (ρ : P' ⟶ P) (g : X' ⟶ X)
    (HP : IsPullback ρ (P' ↘ Spec (CommRingCat.of L)) (P ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (β : X ⟶ P) (β' : X' ⟶ P') [IsDominant β']
    (hβ : g ≫ β = β' ≫ ρ)
    (hβGround : β' ≫ (P' ↘ Spec (CommRingCat.of L)) = (X' ↘ Spec (CommRingCat.of L)))
    (j : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ P)
    (j' : Spec (CommRingCat.of (MvPolynomial (Fin 2) L)) ⟶ P')
    [IsOpenImmersion j'] [IsDominant j']
    (hj' : j' ≫ (P' ↘ Spec (CommRingCat.of L)) =
      Spec.map (CommRingCat.ofHom (algebraMap L (MvPolynomial (Fin 2) L))))
    (hChart : j' ≫ ρ = Spec.map
      (CommRingCat.ofHom (MvPolynomial.map (algebraMap k L))) ≫ j)
    (e : X'.functionField ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    (hRead : ∀ r : P'.functionField, e (β'.functionFieldMap r) =
      (j'.functionFieldAlgEquivOfIsOpenImmersion hj' (FractionRing (MvPolynomial (Fin 2) L))) r)
    (σ : L ≃ₐ[k] L) (a : X' ≅ X')
    (hProj : a.hom ≫ g = g)
    (hGround : a.hom ≫ (X' ↘ Spec (CommRingCat.of L)) =
      (X' ↘ Spec (CommRingCat.of L)) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) :
    ∀ f : MvPolynomial (Fin 2) L,
      a.hom.functionFieldMap (e.symm
        (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) f)) =
      e.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (MvPolynomial.map σ.toRingHom f)) := by
  let A := MvPolynomial (Fin 2) k
  let B := MvPolynomial (Fin 2) L
  let τ : A →+* B := MvPolynomial.map (algebraMap k L)
  let μ : B →+* B := MvPolynomial.map σ.toRingHom
  let s := Spec.map (CommRingCat.ofHom σ.toRingHom)
  let u := Spec.map (CommRingCat.ofHom μ)
  let v := Spec.map (CommRingCat.ofHom τ)
  obtain ⟨aP,hPProj,_,hPGround,_,_⟩ :=
    NativeScalarFieldAutomorphism.actual_native_cartesian_field_automorphism
      (P ↘ Spec (CommRingCat.of k)) (P' ↘ Spec (CommRingCat.of L)) ρ HP σ
  have hβσ : a.hom ≫ β' = β' ≫ aP.hom := by
    apply HP.hom_ext
    · calc
        _ = a.hom ≫ (β' ≫ ρ) := Category.assoc _ _ _
        _ = a.hom ≫ (g ≫ β) := congrArg (a.hom ≫ ·) hβ.symm
        _ = (a.hom ≫ g) ≫ β := (Category.assoc _ _ _).symm
        _ = g ≫ β := congrArg (· ≫ β) hProj
        _ = β' ≫ ρ := hβ
        _ = β' ≫ (aP.hom ≫ ρ) := congrArg (β' ≫ ·) hPProj.symm
        _ = _ := (Category.assoc _ _ _).symm
    · calc
        _ = a.hom ≫ (β' ≫ (P' ↘ Spec (CommRingCat.of L))) := Category.assoc _ _ _
        _ = a.hom ≫ (X' ↘ Spec (CommRingCat.of L)) :=
          congrArg (a.hom ≫ ·) hβGround
        _ = (X' ↘ Spec (CommRingCat.of L)) ≫ s := hGround
        _ = (β' ≫ (P' ↘ Spec (CommRingCat.of L))) ≫ s :=
          congrArg (· ≫ s) hβGround.symm
        _ = β' ≫ ((P' ↘ Spec (CommRingCat.of L)) ≫ s) := Category.assoc _ _ _
        _ = β' ≫ (aP.hom ≫ (P' ↘ Spec (CommRingCat.of L))) :=
          congrArg (β' ≫ ·) hPGround.symm
        _ = _ := (Category.assoc _ _ _).symm
  have hμτ : CommRingCat.ofHom τ ≫ CommRingCat.ofHom μ = CommRingCat.ofHom τ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change μ (τ r) = τ r
    apply MvPolynomial.ext
    intro d
    let t : MvPolynomial (Fin 2) k := r
    calc
      _ = σ.toRingHom ((MvPolynomial.map (algebraMap k L) t).coeff d) :=
        coeff_map σ.toRingHom (MvPolynomial.map (algebraMap k L) t) d
      _ = σ.toRingHom (algebraMap k L (t.coeff d)) :=
        congrArg σ.toRingHom (coeff_map (algebraMap k L) t d)
      _ = algebraMap k L (t.coeff d) := σ.commutes (t.coeff d)
      _ = _ := (coeff_map (algebraMap k L) t d).symm
  have hμC : CommRingCat.ofHom (algebraMap L B) ≫ CommRingCat.ofHom μ =
      CommRingCat.ofHom σ.toRingHom ≫ CommRingCat.ofHom (algebraMap L B) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change MvPolynomial.map σ.toRingHom (C c : MvPolynomial (Fin 2) L) = C (σ c)
    exact MvPolynomial.map_C σ.toRingHom c
  have huv : u ≫ v = v := by
    change Spec.map (CommRingCat.ofHom μ) ≫ Spec.map (CommRingCat.ofHom τ) = _
    rw [← Spec.map_comp,hμτ]
  have huGround : u ≫ Spec.map (CommRingCat.ofHom (algebraMap L B)) =
      Spec.map (CommRingCat.ofHom (algebraMap L B)) ≫ s := by
    change Spec.map (CommRingCat.ofHom μ) ≫ Spec.map (CommRingCat.ofHom (algebraMap L B)) =
      Spec.map (CommRingCat.ofHom (algebraMap L B)) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
    rw [← Spec.map_comp,← Spec.map_comp,hμC]
  have hjσ : j' ≫ aP.hom = u ≫ j' := by
    apply HP.hom_ext
    · calc
        _ = j' ≫ (aP.hom ≫ ρ) := Category.assoc _ _ _
        _ = j' ≫ ρ := congrArg (j' ≫ ·) hPProj
        _ = v ≫ j := hChart
        _ = (u ≫ v) ≫ j := congrArg (· ≫ j) huv.symm
        _ = u ≫ (v ≫ j) := Category.assoc _ _ _
        _ = u ≫ (j' ≫ ρ) := congrArg (u ≫ ·) hChart.symm
        _ = _ := (Category.assoc _ _ _).symm
    · calc
        _ = j' ≫ (aP.hom ≫ (P' ↘ Spec (CommRingCat.of L))) := Category.assoc _ _ _
        _ = j' ≫ ((P' ↘ Spec (CommRingCat.of L)) ≫ s) :=
          congrArg (j' ≫ ·) hPGround
        _ = (j' ≫ (P' ↘ Spec (CommRingCat.of L))) ≫ s := (Category.assoc _ _ _).symm
        _ = Spec.map (CommRingCat.ofHom (algebraMap L B)) ≫ s := congrArg (· ≫ s) hj'
        _ = u ≫ Spec.map (CommRingCat.ofHom (algebraMap L B)) := huGround.symm
        _ = u ≫ (j' ≫ (P' ↘ Spec (CommRingCat.of L))) := congrArg (u ≫ ·) hj'.symm
        _ = _ := (Category.assoc _ _ _).symm
  let _ : IsIso (CommRingCat.ofHom μ) :=
    inferInstanceAs (IsIso (MvPolynomial.mapEquiv (Fin 2) σ.toRingEquiv).toCommRingCatIso.hom)
  let _ : IsDominant (Spec.map (CommRingCat.ofHom μ)) := inferInstance
  intro f
  exact NativeAffineCoordinateNaturality.actual_native_blowdown_affine_fraction_naturality
    j' j' hj' hj' aP.hom μ hjσ β' β' a.hom hβσ e e hRead hRead f

end
end EPI.NativeScalarGaloisAffineCoordinateAction
