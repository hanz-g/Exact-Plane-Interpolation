import EPIPaperISexticOriginalCobleOriginalGammaCoframeAxisPuncture

/-! Transport actual regular binary functions to the actual affine quotient
of the old strict-transform ideal. In particular their unit witnesses are
not lifted as units of the ambient old ring; only the quotient acts. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {T : Scheme.{u}} (a : T ⟶ OriginalCobleGluedOldArm K)
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev g := originalCobleActualStrictTransformInclusion K
private abbrev G := Γ(T,⊤)

abbrev OriginalCobleActualGammaInAffine := ((D K).comap a).subscheme

abbrev originalCobleActualGammaInAffineInclusion :
    OriginalCobleActualGammaInAffine K a ⟶ T := ((D K).comap a).subschemeι

def originalCobleActualGammaInAffineToGamma :
    OriginalCobleActualGammaInAffine K a ⟶ OriginalCobleActualStrictTransform K :=
  ((D K).comapIso a).hom ≫ pullback.snd a (g K)

theorem originalCobleActualGammaInAffine_cartesian :
    IsPullback (originalCobleActualGammaInAffineInclusion K a)
      (originalCobleActualGammaInAffineToGamma K a) a (g K) := by
  let e := (D K).comapIso a
  have ht : e.hom ≫ pullback.fst a (g K) = originalCobleActualGammaInAffineInclusion K a :=
    (D K).comapIso_hom_fst a
  have he : originalCobleActualGammaInAffineInclusion K a ≫ a =
      originalCobleActualGammaInAffineToGamma K a ≫ g K :=
    ((congrArg (fun f => f ≫ a) ht.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun f => e.hom ≫ f) pullback.condition).trans
          (Category.assoc _ _ _).symm)))
  exact IsPullback.of_iso_pullback ⟨he⟩ e ht rfl

theorem originalCobleActualGammaInAffine_open [IsOpenImmersion a] :
    IsOpenImmersion (originalCobleActualGammaInAffineToGamma K a) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (originalCobleActualGammaInAffine_cartesian K a) inferInstance

variable [IsAffine T]
abbrev originalCobleActualGammaInAffineIdeal : Ideal (G (T := T)) :=
  ((D K).comap a).ideal ⟨⊤,isAffineOpen_top T⟩

private theorem originalCobleActualGammaInAffine_ker :
    originalCobleActualGammaInAffineIdeal K a =
      (originalCobleActualGammaInAffineInclusion K a).appTop.hom.ker := by
  let I := (D K).comap a
  let i := originalCobleActualGammaInAffineInclusion K a
  let U : T.affineOpens := ⟨⊤,isAffineOpen_top T⟩
  let _ : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion I.subschemeι)
  exact ((congrArg (fun L : T.IdealSheafData => L.ideal U) I.ker_subschemeι).symm).trans
    (Scheme.Hom.ker_apply i U)

private theorem originalCobleActualGammaInAffine_surj :
    Function.Surjective (originalCobleActualGammaInAffineInclusion K a).appTop.hom := by
  let i := originalCobleActualGammaInAffineInclusion K a
  let I := (D K).comap a
  let _ : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion I.subschemeι)
  exact i.app_surjective ⊤ (isAffineOpen_top T)

def originalCobleActualGammaInAffineQuotient :
    (G (T := T) ⧸ originalCobleActualGammaInAffineIdeal K a) ≃+*
      Γ(OriginalCobleActualGammaInAffine K a,⊤) :=
  (Ideal.quotEquivOfEq (originalCobleActualGammaInAffine_ker K a)).trans
    (RingHom.quotientKerEquivOfSurjective (originalCobleActualGammaInAffine_surj K a))

theorem originalCobleActualGammaInAffineQuotient_read (x : G (T := T)) :
    originalCobleActualGammaInAffineQuotient K a
      (Ideal.Quotient.mk (originalCobleActualGammaInAffineIdeal K a) x) =
        (originalCobleActualGammaInAffineInclusion K a).appTop x := by
  simp only [originalCobleActualGammaInAffineQuotient,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

abbrev originalCobleActualGammaInAffineToBinary :
    OriginalCobleActualGammaInAffine K a ⟶ Proj (grade K) :=
  originalCobleActualGammaInAffineToGamma K a ≫ (originalCobleStrictTransformIsoSource K).hom

def originalCobleActualGammaInAffineBinaryScalar (V : (Proj (grade K)).Opens)
    (hV : ⊤ ≤ (originalCobleActualGammaInAffineToBinary K a) ⁻¹ᵁ V) :
    Γ(Proj (grade K),V) →+* (G (T := T) ⧸ originalCobleActualGammaInAffineIdeal K a) :=
  (originalCobleActualGammaInAffineQuotient K a).symm.toRingHom.comp
    ((originalCobleActualGammaInAffineToBinary K a).appLE V ⊤ hV).hom

theorem originalCobleActualGammaInAffineBinaryScalar_read (V : (Proj (grade K)).Opens)
    (hV : ⊤ ≤ (originalCobleActualGammaInAffineToBinary K a) ⁻¹ᵁ V) (x : Γ(Proj (grade K),V)) :
    originalCobleActualGammaInAffineQuotient K a
      (originalCobleActualGammaInAffineBinaryScalar K a V hV x) =
    (originalCobleActualGammaInAffineToBinary K a).appLE V ⊤ hV x :=
  (originalCobleActualGammaInAffineQuotient K a).apply_symm_apply _

end EPIPaperISexticProj.E0AlgebraicSpecialization
