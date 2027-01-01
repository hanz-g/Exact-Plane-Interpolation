import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Ideal.Maps

/-! A ring pushout criterion keeping all four given arrows: when both
horizontal maps are quotient maps, the bottom-right one is the base change
as soon as its kernel is the extension of the upper kernel. -/
namespace BiranII.SurjectiveKernelSquare
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem isPushout_of_surjective_ker_map
    {A B C P : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing P]
    (f : A →+* B) (i : A →+* C) (j : B →+* P) (g : C →+* P)
    (hi : Function.Surjective i) (hj : Function.Surjective j)
    (h : j.comp f = g.comp i) (hK : (RingHom.ker i).map f = RingHom.ker j) :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom i)
      (CommRingCat.ofHom j) (CommRingCat.ofHom g) := by
  let A' := CommRingCat.of A
  let B' := CommRingCat.of B
  let C' := CommRingCat.of C
  let P' := CommRingCat.of P
  let f' : A' ⟶ B' := CommRingCat.ofHom f
  let i' : A' ⟶ C' := CommRingCat.ofHom i
  let j' : B' ⟶ P' := CommRingCat.ofHom j
  let g' : C' ⟶ P' := CommRingCat.ofHom g
  have hw : f' ≫ j' = i' ≫ g' := CommRingCat.hom_ext h
  refine { w := hw, isColimit' := ⟨?_⟩ }
  refine PushoutCocone.isColimitAux' (PushoutCocone.mk j' g' hw) ?_
  intro s
  have hs (a : A) : s.inl.hom (f a) = s.inr.hom (i a) :=
    congrArg (fun u : A' ⟶ s.pt => u.hom a) s.condition
  have hz : RingHom.ker j ≤ RingHom.ker s.inl.hom := by
    rw [← hK]
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change s.inl.hom (f a) = 0
    exact (hs a).trans ((congrArg s.inr.hom (RingHom.mem_ker.mp ha)).trans (map_zero s.inr.hom))
  let d : P' ⟶ s.pt := CommRingCat.ofHom (j.liftOfSurjective hj ⟨s.inl.hom, hz⟩)
  have hdL : j' ≫ d = s.inl := by
    apply CommRingCat.hom_ext
    exact j.liftOfSurjective_comp hj ⟨s.inl.hom, hz⟩
  have hdR : g' ≫ d = s.inr := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := hi x
    change d.hom (g (i a)) = s.inr.hom (i a)
    have he : g (i a) = j (f a) := (DFunLike.congr_fun h a).symm
    have hr : d.hom (j (f a)) = s.inl.hom (f a) :=
      congrArg (fun u : B' ⟶ s.pt => u.hom (f a)) hdL
    exact (congrArg d.hom he).trans (hr.trans (hs a))
  refine ⟨d, hdL, hdR, ?_⟩
  intro e he _
  change j' ≫ e = s.inl at he
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨b, rfl⟩ := hj x
  exact congrArg (fun u : B' ⟶ s.pt => u.hom b) (he.trans hdL.symm)

end
end BiranII.SurjectiveKernelSquare
