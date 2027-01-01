import EPIActualOpenNativeDualTensorEvaluation

/-! Read the genuine ring map on an inverse-image open back in ambient
coordinates, and compare section values on a true open with its ambient
sections naturally in the actual module morphism. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry

namespace EPI.ActualClosedBoundary
universe u
variable {X Y : Scheme.{u}}

private theorem section_eq_zero_of_eqToHom_op_map_eq_zero {U V : X.Opens}
    (h : U = V) (s : Γ(X,V)) (hs : X.presheaf.map (eqToHom h).op s = 0) : s = 0 := by
  subst V
  have hi : (eqToHom (rfl : U = U)).op = 𝟙 (op U) := Subsingleton.elim _ _
  rw [hi] at hs
  have hval := ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) s
  exact (CommRingCat.id_apply (X.presheaf.obj (op U)) s).symm.trans (hval.symm.trans hs)

/-- An actual ambient coefficient lies in the kernel on U if its
transported coefficient is killed on the actual restricted source. -/
theorem ambient_scalar_zero_of_restrictTop_zero (f : X ⟶ Y) (U : Y.Opens)
    (r : Γ(Y,U)) (hr : (morphismRestrict f U).appTop (U.topIso.inv r) = 0) :
    f.app U r = 0 := by
  let W : U.toScheme.Opens := ⊤
  let V : Y.Opens := U.ι ''ᵁ W
  let e : V = U := U.ι_image_top
  let k : (f ⁻¹ᵁ U).ι ''ᵁ ((morphismRestrict f U) ⁻¹ᵁ W) = f ⁻¹ᵁ V :=
    image_morphismRestrict_preimage f U W
  let b : Γ(Y,V) := U.topIso.inv r
  have hApp : (morphismRestrict f U).appTop (U.topIso.inv r) =
      X.presheaf.map (eqToHom k).op (f.app V b) :=
    ConcreteCategory.congr_hom (morphismRestrict_appTop f U) (U.topIso.inv r)
  have hb : f.app V b = 0 :=
    section_eq_zero_of_eqToHom_op_map_eq_zero k (f.app V b) (hApp.symm.trans hr)
  have htop : b = Y.presheaf.map (eqToHom e).op r := rfl
  have hnat : f.app V b =
      X.presheaf.map ((Opens.map f.base).map (eqToHom e)).op (f.app U r) := by
    rw [htop]
    exact ConcreteCategory.congr_hom (f.naturality (eqToHom e).op) r
  let e' : f ⁻¹ᵁ V = f ⁻¹ᵁ U := congrArg (fun Q : Y.Opens => f ⁻¹ᵁ Q) e
  have hm : (Opens.map f.base).map (eqToHom e) = eqToHom e' := Subsingleton.elim _ _
  rw [hm] at hnat
  exact section_eq_zero_of_eqToHom_op_map_eq_zero e' (f.app U r) (hnat.symm.trans hb)

/-- Reading a global section on the true open scheme back in ambient
sections commutes with the original module morphism. -/
theorem nativeOpenTopLinearEquiv_natural {A B : Y.Modules} (m : A ⟶ B) (U : Y.Opens)
    (s : Γ(A.restrict U.ι,⊤)) :
    nativeOpenTopLinearEquiv B U
      (Scheme.Modules.Hom.app (X := U.toScheme) ((restrictFunctor U.ι).map m) ⊤ s) =
      Scheme.Modules.Hom.app (X := Y) m U (nativeOpenTopLinearEquiv A U s) := by
  let V : Y.Opens := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
  let q : op V ⟶ op U := (eqToHom U.ι_image_top.symm).op
  change B.presheaf.map q (Scheme.Modules.Hom.app (X := Y) m V s) =
    Scheme.Modules.Hom.app (X := Y) m U (A.presheaf.map q s)
  exact (ConcreteCategory.congr_hom (m.mapPresheaf.naturality q) s).symm

end EPI.ActualClosedBoundary
