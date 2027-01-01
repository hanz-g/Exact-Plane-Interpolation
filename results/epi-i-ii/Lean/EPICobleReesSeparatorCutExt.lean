import EPICobleReesSeparatorCutMap

/-! Coefficient uniqueness on the genuine cut. Keep the affine-blowup
uniqueness proof separate from a comparison's particular endomorphisms. -/
namespace EPI.CobleReesSeparatorCut
open BiranII
noncomputable section

universe u
variable {R D : Type u} [CommRing R] [CommRing D]

private theorem fraction_ringHom_unique (I : Ideal R) (a : actualReesIndex I)
    (c : R →+* D) (f g : FractionChart I a →+* D)
    (hf : ∀ x : R, f (algebraMap R (FractionChart I a) x) = c x)
    (hg : ∀ x : R, g (algebraMap R (FractionChart I a) x) = c x)
    (ha : IsLeftRegular (c a.val)) : f = g := by
  let _ : Algebra R D := c.toAlgebra
  let f₁ : FractionChart I a →ₐ[R] D := { f with commutes' := hf }
  let g₁ : FractionChart I a →ₐ[R] D := { g with commutes' := hg }
  have h : f₁ = g₁ :=
    Ideal.affineBlowup_algHom_ext (A := R) (B := D)
      (I := I) (a := a.val) (S := Localization.Away a.val) ha
  exact congrArg (fun b : FractionChart I a →ₐ[R] D => b.toRingHom) h

private theorem native_ringHom_unique (I : Ideal R) (a : actualReesIndex I)
    (c : R →+* D) (f g : actualReesChart I a →+* D)
    (hf : ∀ x : R, f (algebraMap R (actualReesChart I a) x) = c x)
    (hg : ∀ x : R, g (algebraMap R (actualReesChart I a) x) = c x)
    (ha : IsLeftRegular (c a.val)) : f = g := by
  let e := (nativeToFractionChart I a).toRingEquiv
  have eh (x : R) : e.symm (algebraMap R (FractionChart I a) x) =
      algebraMap R (actualReesChart I a) x :=
    e.injective ((e.apply_symm_apply _).trans (nativeToFractionChart_coeff I a x).symm)
  have h : f.comp e.symm.toRingHom = g.comp e.symm.toRingHom :=
    fraction_ringHom_unique I a c _ _
      (fun x => (congrArg f (eh x)).trans (hf x))
      (fun x => (congrArg g (eh x)).trans (hg x)) ha
  apply RingHom.ext
  intro z
  have h' := RingHom.congr_fun h (e z)
  change f (e.symm (e z)) = g (e.symm (e z)) at h'
  simpa only [RingEquiv.symm_apply_apply] using h'

theorem cut_ringHom_unique (I : Ideal R) (a : actualReesIndex I) (s : R)
    (c : R →+* D) (f g : Cut I a s →+* D)
    (hf : ∀ x : R, f (coefficient I a s x) = c x)
    (hg : ∀ x : R, g (coefficient I a s x) = c x)
    (ha : IsLeftRegular (c a.val)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R (actualReesChart I a) s))
  change f.comp (includeChart I a s) = g.comp (includeChart I a s)
  exact native_ringHom_unique I a c _ _ hf hg ha

end
end EPI.CobleReesSeparatorCut
