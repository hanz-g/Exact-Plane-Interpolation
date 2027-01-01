import BiranIIOriginalPointedCoordinateGraph
import BiranIISurjectiveKernelSquare

/-! Literal polynomial parameter cut, placed inside the given over-A¹
open chart by a genuine open base change, with the unchanged residue leg. -/
namespace BiranII.OriginalFirstAffineParameterZeroFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPointedCoordinateGraph BiranII.SurjectiveKernelSquare
set_option autoImplicit false
noncomputable section
universe u

theorem actual_affine_parameter_zero_quotient_cartesian
    {k B : Type u} [Field k] [CommRing B] (f : Polynomial k →+* B) :
    let I : Ideal B := Ideal.span ({f Polynomial.X} : Set B)
    let q : B →+* B ⧸ I := Ideal.Quotient.mk I
    let g : k →+* B ⧸ I := q.comp (f.comp Polynomial.C)
    IsPullback (Spec.map (CommRingCat.ofHom q)) (Spec.map (CommRingCat.ofHom g))
      (Spec.map (CommRingCat.ofHom f)) (parameterZero (k := k)) := by
  intro I q g
  let ev : Polynomial k →+* k := Polynomial.evalRingHom (0 : k)
  have hf : q.comp f = g.comp ev := by
    apply Polynomial.ringHom_ext
    · intro r
      change q (f (Polynomial.C r)) = g (Polynomial.eval (0 : k) (Polynomial.C r))
      rw [Polynomial.eval_C]
      rfl
    · change q (f Polynomial.X) = g (Polynomial.eval (0 : k) Polynomial.X)
      rw [Polynomial.eval_X, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (f Polynomial.X))
  have hker : (RingHom.ker ev).map f = RingHom.ker q := by
    change (RingHom.ker (Polynomial.evalRingHom (0 : k))).map f =
      RingHom.ker (Ideal.Quotient.mk I)
    rw [Polynomial.ker_evalRingHom, Ideal.map_span, Set.image_singleton, Ideal.mk_ker]
    change Ideal.span ({f (Polynomial.X - Polynomial.C 0)} : Set B) =
      Ideal.span ({f Polynomial.X} : Set B)
    rw [map_zero, sub_zero]
  have P : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom ev)
      (CommRingCat.ofHom q) (CommRingCat.ofHom g) :=
    isPushout_of_surjective_ker_map f ev q g
      (Polynomial.eval_surjective (0 : k)) Ideal.Quotient.mk_surjective hf hker
  exact isPullback_SpecMap_of_isPushout _ _ _ _ P

theorem actual_open_affine_parameter_zero_chart
    {k B : Type u} [Field k] [CommRing B] {Y : Scheme.{u}}
    (Pu : Y ⟶ Spec (CommRingCat.of (Polynomial k)))
    (β : Spec (CommRingCat.of B) ⟶ Y) (f : Polynomial k →+* B)
    (hβ : β ≫ Pu = Spec.map (CommRingCat.ofHom f)) (hOpen : IsOpenImmersion β) :
    let I : Ideal B := Ideal.span ({f Polynomial.X} : Set B)
    let q : B →+* B ⧸ I := Ideal.Quotient.mk I
    let g : k →+* B ⧸ I := q.comp (f.comp Polynomial.C)
    let z := parameterZero (k := k)
    ∃ l : Spec (CommRingCat.of (B ⧸ I)) ⟶ pullback Pu z,
      IsPullback (Spec.map (CommRingCat.ofHom q)) l β (pullback.fst Pu z) ∧
      IsOpenImmersion l ∧ l ≫ pullback.snd Pu z = Spec.map (CommRingCat.ofHom g) := by
  intro I q g z
  let a := Spec.map (CommRingCat.ofHom q)
  let b := Spec.map (CommRingCat.ofHom g)
  have H : IsPullback a b (β ≫ Pu) z := by
    rw [hβ]
    exact actual_affine_parameter_zero_quotient_cartesian f
  let l := pullback.lift (a ≫ β) b ((Category.assoc a β Pu).trans H.w)
  have h₁ : l ≫ pullback.fst Pu z = a ≫ β := pullback.lift_fst _ _ _
  have h₂ : l ≫ pullback.snd Pu z = b := pullback.lift_snd _ _ _
  have Hb : IsPullback (pullback.fst Pu z) (pullback.snd Pu z) Pu z :=
    IsPullback.of_hasPullback Pu z
  have H' : IsPullback a (l ≫ pullback.snd Pu z) (β ≫ Pu) z := by
    rw [h₂]
    exact H
  have Htop : IsPullback a l β (pullback.fst Pu z) :=
    H'.of_bot h₁.symm Hb
  exact ⟨l, Htop, MorphismProperty.of_isPullback (P := @IsOpenImmersion) Htop hOpen, h₂⟩

end
end BiranII.OriginalFirstAffineParameterZeroFibre
