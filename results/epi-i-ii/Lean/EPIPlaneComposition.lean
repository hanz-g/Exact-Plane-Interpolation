import EPI.SeamBlowBaseFiber

/-! Composition of the actual projective-plane morphisms. -/
namespace EPI.Incidence.Coble.BlowBase
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open PlaneBase ProjectiveMarks BlowCenter
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable (σ : R →+* S) (ρ : S →+* T)

theorem coefficient_comp :
    planeMap ρ ≫ planeMap σ = planeMap (ρ.comp σ) := by
  unfold planeMap PlaneBase.project
  rw [← Proj.map_comp]
  refine Proj.map_congr (GradedRingHom.ext ?_) _ _
  intro F
  exact MvPolynomial.map_map σ ρ F

theorem underlying_comp :
    ofRing ρ ≫ ofRing σ = ofRing (ρ.comp σ) := by
  unfold ofRing
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]

variable {W : Ten → Fin 2 → R} {U : Ten → Fin 2 → S} {V : Ten → Fin 2 → T}

theorem triangle {τ : R →+* T} (h : ρ.comp σ = τ)
    {i : Surface V ⟶ Surface W} {f : Surface U ⟶ Surface W}
    (e : IsPullback i (BlowCenter.family V) (BlowCenter.family W) (ofRing τ))
    (a : down V ≫ planeMap τ = i ≫ down W)
    (b : IsPullback (down U) f (planeMap σ) (down W)) :
    ∃ j : Surface V ⟶ Surface U, j ≫ f = i ∧ down V ≫ planeMap ρ = j ≫ down U ∧
      IsPullback j (BlowCenter.family V) (BlowCenter.family U) (ofRing ρ) := by
  have w : (down V ≫ planeMap ρ) ≫ planeMap σ = i ≫ down W := by
    rw [Category.assoc,coefficient_comp,h,a]
  let j := b.lift _ _ w
  have jf : j ≫ f = i := b.lift_snd _ _ w
  have jd : j ≫ down U = down V ≫ planeMap ρ := b.lift_fst _ _ w
  refine ⟨j,jf,jd.symm,?_⟩
  have r : IsPullback (j ≫ f) (BlowCenter.family V) (BlowCenter.family W)
      (ofRing ρ ≫ ofRing σ) := by rw [jf,underlying_comp,h]; exact e
  apply r.of_right _ (b.flip.paste_vert (plane_square σ))
  unfold BlowCenter.family
  rw [← Category.assoc,jd,Category.assoc,(plane_square ρ).w,Category.assoc]

end
end EPI.Incidence.Coble.BlowBase
