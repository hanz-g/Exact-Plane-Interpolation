import BiranIIOriginalSurfaceAffineZeroMark
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monomial

/-! The same affine parameter arrow used to read (p,0) is the pullback of
the chosen open chart of Y, before forming any blowup. -/
namespace BiranII.OriginalSurfaceAffineParameterOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark
set_option autoImplicit false
noncomputable section
universe u

theorem polynomial_parameter_ring_pushout
    {k A : Type u} [CommRing k] [CommRing A] (f : k →+* A) :
    IsPushout (CommRingCat.ofHom f)
      (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))
      (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))
      (CommRingCat.ofHom (Polynomial.mapRingHom f)) := by
  let a := CommRingCat.ofHom f
  let ck := CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)
  let cA := CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)
  let aP := CommRingCat.ofHom (Polynomial.mapRingHom f)
  have h : a ≫ cA = ck ≫ aP :=
    CommRingCat.hom_ext (Polynomial.mapRingHom_comp_C f).symm
  let desc (s : PushoutCocone a ck) : CommRingCat.of (Polynomial A) ⟶ s.pt :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom s.inl.hom
      (s.inr.hom (Polynomial.X : Polynomial k)))
  change IsPushout a ck cA aP
  refine IsPushout.of_isColimit' ⟨h⟩ (PushoutCocone.IsColimit.mk h desc ?_ ?_ ?_)
  · intro s
    apply CommRingCat.hom_ext
    change (Polynomial.eval₂RingHom s.inl.hom
      (s.inr.hom (Polynomial.X : Polynomial k))).comp Polynomial.C = s.inl.hom
    exact Polynomial.eval₂RingHom_comp_C _ _
  · intro s
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro b
      change Polynomial.eval₂ s.inl.hom (s.inr.hom (Polynomial.X : Polynomial k))
        ((Polynomial.C b).map f) = s.inr.hom (Polynomial.C b)
      rw [Polynomial.map_C, Polynomial.eval₂_C]
      exact congrArg (fun g : CommRingCat.of k ⟶ s.pt => g.hom b) s.condition
    · change Polynomial.eval₂ s.inl.hom (s.inr.hom (Polynomial.X : Polynomial k))
        ((Polynomial.X : Polynomial k).map f) = s.inr.hom Polynomial.X
      rw [Polynomial.map_X, Polynomial.eval₂_X]
  · intro s m hA hP
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro b
      change m.hom (Polynomial.C b) = Polynomial.eval₂ s.inl.hom
        (s.inr.hom (Polynomial.X : Polynomial k)) (Polynomial.C b)
      rw [Polynomial.eval₂_C]
      exact congrArg (fun g : CommRingCat.of A ⟶ s.pt => g.hom b) hA
    · have hx := congrArg (fun g : CommRingCat.of (Polynomial k) ⟶ s.pt =>
        g.hom (Polynomial.X : Polynomial k)) hP
      change m.hom ((Polynomial.X : Polynomial k).map f) = s.inr.hom Polynomial.X at hx
      rw [Polynomial.map_X] at hx
      change m.hom Polynomial.X = Polynomial.eval₂ s.inl.hom
        (s.inr.hom (Polynomial.X : Polynomial k)) Polynomial.X
      rw [Polynomial.eval₂_X]
      exact hx

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))

theorem actual_surface_affine_parameter_cartesian :
    IsPullback (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))
      (pullback.fst π (originalParameterProjection k)) v := by
  let t := originalParameterProjection k
  let c := Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))
  let aP := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k A)))
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  have j₁ : j ≫ pullback.fst π t = c ≫ v := by
    dsimp only [j, originalSurfaceAffineParameterMap]
    exact pullback.lift_fst _ _ _
  have j₂ : j ≫ pullback.snd π t = aP := by
    dsimp only [j, originalSurfaceAffineParameterMap]
    exact pullback.lift_snd _ _ _
  have hBig : IsPullback (j ≫ pullback.snd π t) c t (v ≫ π) := by
    rw [j₂, hv]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (polynomial_parameter_ring_pushout (algebraMap k A))).flip
  exact hBig.of_right j₁ (IsPullback.of_hasPullback π t).flip

variable [IsOpenImmersion v]

theorem actual_surface_affine_parameter_open_immersion :
    IsOpenImmersion (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (actual_surface_affine_parameter_cartesian (v := v) (π := π) (hv := hv)).flip inferInstance

end
end BiranII.OriginalSurfaceAffineParameterOpen
