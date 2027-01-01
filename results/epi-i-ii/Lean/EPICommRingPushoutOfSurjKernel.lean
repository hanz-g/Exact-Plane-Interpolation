import Mathlib.AlgebraicGeometry.Pullbacks

/-! Ring-categorical pushout identified by a full extension of a kernel,
without assuming flatness or inferring reducedness from prime spectra. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits

universe u
namespace EPI.CommRingPushoutOfSurjKernel

theorem isPushout {A B C P : CommRingCat.{u}} (f : A ⟶ B) (r : A ⟶ C)
    (e : B ⟶ P) (d : C ⟶ P)
    (hr : Function.Surjective r.hom) (he : Function.Surjective e.hom)
    (hk : RingHom.ker e.hom = (RingHom.ker r.hom).map f.hom)
    (hw : f ≫ e = r ≫ d) :
    IsPushout f r e d := by
  refine IsPushout.mk' hw ?_ ?_
  · intro T φ φ' hl _
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := he y
    exact DFunLike.congr_fun
      (congrArg (fun g : B ⟶ T => g.hom) hl) x
  · intro T a b hab
    have hab' (x : A) : a.hom (f.hom x) = b.hom (r.hom x) :=
      DFunLike.congr_fun (congrArg (fun g : A ⟶ T => g.hom) hab) x
    have hker : RingHom.ker e.hom ≤ RingHom.ker a.hom := by
      rw [hk]
      apply (Ideal.map_le_iff_le_comap).2
      intro x hx
      change f.hom x ∈ RingHom.ker a.hom
      have hx₀ : r.hom x = 0 := RingHom.mem_ker.mp hx
      exact RingHom.mem_ker.mpr
        ((hab' x).trans ((congrArg b.hom hx₀).trans (map_zero b.hom)))
    let l : P ⟶ T := CommRingCat.ofHom (e.hom.liftOfSurjective he ⟨a.hom, hker⟩)
    have hl : e ≫ l = a := by
      apply CommRingCat.hom_ext
      exact RingHom.liftOfSurjective_comp e.hom he ⟨a.hom, hker⟩
    refine ⟨l, hl, ?_⟩
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hr y
    have hw' : e.hom (f.hom x) = d.hom (r.hom x) :=
      DFunLike.congr_fun (congrArg (fun g : A ⟶ P => g.hom) hw) x
    change l.hom (d.hom (r.hom x)) = b.hom (r.hom x)
    rw [← hw']
    exact (DFunLike.congr_fun (congrArg (fun g : B ⟶ T => g.hom) hl) (f.hom x)).trans (hab' x)

end EPI.CommRingPushoutOfSurjKernel
