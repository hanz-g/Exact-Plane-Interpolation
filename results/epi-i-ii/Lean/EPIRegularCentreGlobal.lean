/-
Portions adapted from TauCeti.AlgebraicGeometry.Blowup.Cohomology.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The local hypothesis here allows disjoint centres and arbitrary regular pairs.
-/
import EPIRegularCentreAffine
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Pullback

namespace EPI.Incidence.Coble.CentreCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingTheory.Sequence reesAlgebra
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry nonZeroDivisors
noncomputable section
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {I : X.IdealSheafData}


theorem app_of_chart {Y V : Scheme.{u}} (r : Y ⟶ X)
    {U : X.Opens} (S : Scheme.{u}) (e₀ : U.toScheme ≅ S)
    (f : V ⟶ S) (g : Function.Bijective f.appTop) (j : V ⟶ Y)
    (b : IsPullback (f ≫ e₀.inv) j U.ι r) : IsIso (r.app U) := by
  have : IsIso f.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr g
  let e := b.isoIsPullback _ _ (isPullback_morphismRestrict r U)
  have he : e.hom ≫ (r ∣_ U) = f ≫ e₀.inv :=
    b.isoIsPullback_hom_fst _ _ (isPullback_morphismRestrict r U)
  have u : (r ∣_ U).appTop ≫ e.hom.appTop = e₀.inv.appTop ≫ f.appTop :=
    congrArg Scheme.Hom.appTop he
  have : IsIso e.hom.appTop := Scheme.Γ.map_isIso e.hom.op
  have : IsIso e₀.inv.appTop := Scheme.Γ.map_isIso e₀.inv.op
  have v : IsIso ((r ∣_ U).appTop ≫ e.hom.appTop) := by rw [u]; infer_instance
  have w : IsIso ((r ∣_ U).app ⊤) :=
    IsIso.of_isIso_comp_right (r ∣_ U).appTop e.hom.appTop
  rw [morphismRestrict_app'] at w
  rw [Scheme.Hom.app_eq_appLE]
  exact (r.appLE_congr _ (show U.ι ''ᵁ ⊤ = U by simp)
    (show (r ⁻¹ᵁ U).ι ''ᵁ ⊤ = r ⁻¹ᵁ U by simp) (fun m => IsIso m)).mp w

theorem app_of_good {Y : Scheme.{u}} (r : Y ⟶ X)
    {U : X.Opens} {R : Type u} [CommRing R] (e : U.toScheme ≅ Spec (CommRingCat.of R))
    {J : Ideal R} (a : Good J) (j : Proj (grade J) ⟶ Y)
    (b : IsPullback (Proj.toSpecCoeff (grade J) ≫ e.inv) j U.ι r) :
    IsIso (r.app U) :=
  app_of_chart r _ e (Proj.toSpecCoeff (grade J)) a.1 j b

variable [IsLocallyNoetherian X]

theorem functions_affine (p : Pairs I) {U : X.Opens} (h : IsAffineOpen U) :
    IsIso (I.blowupToBase.app U) := by
  exact app_of_good (R:=Γ(X,U)) I.blowupToBase h.isoSpec (affine p h) (I.blowupChart h) (I.isPullback_blowupChart h)

theorem functions (p : Pairs I) (U : X.Opens) : IsIso (I.blowupToBase.app U) := by
  refine I.blowupToBase.isIso_app_of_isBasis (B := fun V : X.affineOpens => V.val)
    ?_ (fun V => functions_affine p V.property) U
  simpa using X.isBasis_affineOpens

theorem higher (p : Pairs I) (n : ℕ) :
    IsZero ((I.blowupToBase.higherDirectImage (n+1)).obj
      (SheafOfModules.unit I.blowup.ringCatSheaf)) := by
  refine I.blowupToBase.isZero_higherDirectImage_succ_of_isBasis _ n
    X.isBasis_affineOpens fun U h => ?_
  let g := I.blowupChart h
  have : IsOpenImmersion g := MorphismProperty.of_isPullback
    (I.isPullback_blowupChart h) (inferInstance : IsOpenImmersion U.ι)
  let e := cohomologyOnOpensRangeIso g (SheafOfModules.unit I.blowup.ringCatSheaf) (n+1)
  let l := (cohomologyFunctor _ (n+1)).mapIso (restrictUnitIso g)
  rw [← opensRange_blowupChart _ h]
  exact @Equiv.subsingleton _ _ (e ≪≫ l).addCommGroupIsoToAddEquiv.toEquiv
    ((affine p h).2 (n+1) (Nat.succ_pos n))

end
end EPI.Incidence.Coble.CentreCohomology
