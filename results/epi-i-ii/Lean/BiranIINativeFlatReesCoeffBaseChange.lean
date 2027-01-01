import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.RingTheory.ReesAlgebra.BaseChange

/-! The native Proj comparison for a flat change of the coefficient ring
also preserves the coefficient projection and uses the mapped ideal.
For the original selected fibre the flat scalar is the actual open residue K→k. -/
namespace BiranII.NativeFlatReesCoeffBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open reesAlgebra
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_flat_rees_coefficient_cartesian
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (I : Ideal R) :
    let G := grade I
    let H := fun n => (G n).baseChange S
    let J := I.map (algebraMap R S)
    let q := Spec.map (CommRingCat.ofHom (algebraMap R S))
    ∃ e : Proj (grade J) ≅ Proj H,
      e.hom ≫ Proj.toSpecCoeff H = Proj.toSpecCoeff (grade J) ∧
      IsPullback (e.hom ≫ Proj.baseChangeProjection G S)
        (Proj.toSpecCoeff (grade J)) (Proj.toSpecCoeff G) q := by
  intro G H J q
  let f := baseChangeGradedAlgHom I S
  let g := baseChangeGradedAlgHomSymm I S
  let e : Proj (grade J) ≅ Proj H :=
    Proj.mapIso f.toGradedRingHom g.toGradedRingHom
      (baseChangeGradedAlgHom_rightInverse I S) (baseChangeGradedAlgHom_leftInverse I S)
  have he : e.hom ≫ Proj.toSpecCoeff H = Proj.toSpecCoeff (grade J) := by
    unfold e
    rw [Proj.mapIso_hom]
    exact Proj.map_toSpecCoeff H _ _ fun s => Subtype.ext (f.commutes s)
  refine ⟨e,he,?_⟩
  refine (Proj.isPullback_baseChange G S).of_iso e.symm (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · simp [-Proj.mapIso_hom, -Proj.mapIso_inv]
  · simp [← he, -Proj.mapIso_hom, -Proj.mapIso_inv]
    rfl
  · simp
  · simp
    rfl

end
end BiranII.NativeFlatReesCoeffBaseChange
