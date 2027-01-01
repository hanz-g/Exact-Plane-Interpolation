import TauCeti.AlgebraicGeometry.Scheme.Opens
import EPIPaperISexticOriginalAbsoluteNormalizationALocalizedCartesian
import EPIPaperISexticOriginalAbsoluteNormalizationGlobalDefect

/-! Actual open-immersion base change of the pushforward of the structure
sheaf for the original normalization on the original A-chart. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj

open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

private def openAppIsoFromImage {X Y : Scheme.{u}} (a : X ⟶ Y)
    [IsOpenImmersion a] (U : X.Opens) (V : Y.Opens) (h : a ''ᵁ U = V) :
    Γ(Y, V) ≅ Γ(X, U) := by
  subst V
  exact a.appIso U

private theorem openAppIsoFromImage_hom {X Y : Scheme.{u}} (a : X ⟶ Y)
    [IsOpenImmersion a] (U : X.Opens) (V : Y.Opens) (h : a ''ᵁ U = V)
    (e : U ≤ a ⁻¹ᵁ V) :
    (openAppIsoFromImage a U V h).hom = a.appLE V U e := by
  subst V
  exact a.appIso_hom' U

section Cartesian

variable {B A N Q : Scheme.{u}} {f : B ⟶ A} {k : B ⟶ N}
  {j : A ⟶ Q} {n : N ⟶ Q} [IsOpenImmersion j] [IsOpenImmersion k]
  (pb : IsPullback f k j n)

include pb

private theorem openBaseChange_le (U : A.Opens) :
    f ⁻¹ᵁ U ≤ k ⁻¹ᵁ (n ⁻¹ᵁ (j ''ᵁ U)) :=
  (k.preimage_image_eq (f ⁻¹ᵁ U)).ge.trans
    (k.preimage_mono
      (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback pb U).le)

private def openBaseChangeRingIso (U : A.Opens) :
    Γ(N, n ⁻¹ᵁ (j ''ᵁ U)) ≅ Γ(B, f ⁻¹ᵁ U) :=
  openAppIsoFromImage k (f ⁻¹ᵁ U) (n ⁻¹ᵁ (j ''ᵁ U))
    (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback pb U)

private theorem openBaseChangeRingIso_hom (U : A.Opens) :
    (openBaseChangeRingIso pb U).hom =
      k.appLE (n ⁻¹ᵁ (j ''ᵁ U)) (f ⁻¹ᵁ U) (openBaseChange_le pb U) :=
  openAppIsoFromImage_hom k _ _ _ _

private theorem openBaseChangeRingIso_square (U : A.Opens) :
    n.app (j ''ᵁ U) ≫ (openBaseChangeRingIso pb U).hom = (j.appIso U).hom ≫ f.app U := by
  let W := j ''ᵁ U
  let V := f ⁻¹ᵁ U
  let hk := openBaseChange_le pb U
  let hj := (j.preimage_image_eq U).ge
  let hf : V ≤ f ⁻¹ᵁ U := le_rfl
  have hl : n.app W ≫ (openBaseChangeRingIso pb U).hom = (k ≫ n).appLE W V hk :=
    (congrArg (fun q => n.app W ≫ q) (openBaseChangeRingIso_hom pb U)).trans
      (Scheme.Hom.comp_appLE k n W V hk).symm
  have hr : (j.appIso U).hom ≫ f.app U =
      (f ≫ j).appLE W V (hf.trans (f.preimage_mono hj)) := by
    rw [j.appIso_hom', f.app_eq_appLE]
    exact Scheme.Hom.appLE_comp_appLE f j W U V hj hf
  exact hl.trans ((Scheme.Hom.congr_appLE _ pb.w.symm W V hk _).trans hr.symm)

private theorem openBaseChangeRingIso_naturality {U V : A.Opens} (g : op U ⟶ op V) :
    N.presheaf.map ((Opens.map n.base).map (j.opensFunctor.map g.unop)).op ≫
      (openBaseChangeRingIso pb V).hom =
      (openBaseChangeRingIso pb U).hom ≫ B.presheaf.map ((Opens.map f.base).map g.unop).op := by
  rw [openBaseChangeRingIso_hom, openBaseChangeRingIso_hom]
  exact (k.map_appLE _ _).trans (k.appLE_map _ _).symm

end Cartesian

variable (K : Type u) [Field K] [CharZero K]

abbrev originalNormalizationASectionMap :=
  CommRingCat.ofHom (actualImageFactorRing K)

abbrev originalNormalizationARefinedOpen
    (U : (Spec (CommRingCat.of (AffineImageRing K))).Opens) :=
  (originalY0SpecInclusion K) ''ᵁ U

/-- The actual section isomorphism for every open of the original affine
image; the comparison comes from the exact chart into the fixed normalization. -/
def originalNormalizationAPushforwardRingAppIso
    (U : (Spec (CommRingCat.of (AffineImageRing K))).Opens) :
    Γ(literalOriginalAbsoluteNormalization K, (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ
      originalNormalizationARefinedOpen K U) ≅
        Γ(Spec _, (Spec.map (originalNormalizationASectionMap K)) ⁻¹ᵁ U) :=
  openBaseChangeRingIso (literalOriginalNormalizationAChart_isPullback K) U

theorem originalNormalizationAPushforwardRingAppIso_square
    (U : (Spec (CommRingCat.of (AffineImageRing K))).Opens) :
    (literalOriginalAbsoluteNormalizationToQ K).app (originalNormalizationARefinedOpen K U) ≫
      (originalNormalizationAPushforwardRingAppIso K U).hom =
      ((originalY0SpecInclusion K).appIso U).hom ≫
        (Spec.map (originalNormalizationASectionMap K)).app U :=
  openBaseChangeRingIso_square (literalOriginalNormalizationAChart_isPullback K) U

abbrev originalNormalizationAPushforwardOnSpec :
    (Spec (CommRingCat.of (AffineImageRing K))).Modules :=
  (Scheme.Modules.pushforward (Spec.map (originalNormalizationASectionMap K))).obj
    (SheafOfModules.unit (Spec _).ringCatSheaf)

/-- This is the genuine restriction of the original n_* O_N, not a new sheaf
whose sections happen to agree on a presentation. -/
abbrev originalNormalizationAPushforwardRestricted :
    (Spec (CommRingCat.of (AffineImageRing K))).Modules :=
  (Scheme.Modules.restrictFunctor (originalY0SpecInclusion K)).obj
    (literalOriginalAbsNormalizedModulePushforward K)

set_option backward.isDefEq.respectTransparency false in
private def originalNormalizationAPushforwardModuleAppIso
    (U : (Spec (CommRingCat.of (AffineImageRing K))).Opens) :
    (originalNormalizationAPushforwardRestricted K).val.obj (op U) ≅
      (originalNormalizationAPushforwardOnSpec K).val.obj (op U) := by
  let b := originalNormalizationAPushforwardRingAppIso K U
  let f := Spec.map (originalNormalizationASectionMap K)
  let n := literalOriginalAbsoluteNormalizationToQ K
  let j := originalY0SpecInclusion K
  let R := Γ(Spec (CommRingCat.of (AffineImageRing K)), U)
  let T := Γ(literalOriginalAbsoluteNormalization K, n ⁻¹ᵁ (j ''ᵁ U))
  let S := Γ(Spec _, f ⁻¹ᵁ U)
  refine ModuleCat.isoMk
    ((forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).mapIso b) ?_
  intro (r : R)
  ext (x : T)
  change f.app U r * (b.hom x : S) = b.hom (n.app (j ''ᵁ U) ((j.appIso U).inv r) * x)
  let x₀ := (j.appIso U).inv r
  have hS : b.hom (n.app (j ''ᵁ U) x₀) = f.app U ((j.appIso U).hom x₀) :=
    DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (originalNormalizationAPushforwardRingAppIso_square K U)) x₀
  have hR : (j.appIso U).hom x₀ = r := by
    change ((j.appIso U).inv ≫ (j.appIso U).hom) r = r
    rw [Iso.inv_hom_id]
    rfl
  exact (congrArg (fun a : S => a * b.hom x) (hS.trans (congrArg (f.app U) hR))).symm.trans
    (b.hom.hom.map_mul _ _).symm

set_option backward.isDefEq.respectTransparency false in
private def originalNormalizationAPushforwardPresheafIso :
    (Scheme.Modules.toPresheafOfModules (Spec (CommRingCat.of (AffineImageRing K)))).obj
        (originalNormalizationAPushforwardRestricted K) ≅
      (Scheme.Modules.toPresheafOfModules (Spec (CommRingCat.of (AffineImageRing K)))).obj
        (originalNormalizationAPushforwardOnSpec K) := by
  refine PresheafOfModules.isoMk
    (fun U => originalNormalizationAPushforwardModuleAppIso K U.unop) ?_
  intro U V i
  ext x
  have h := openBaseChangeRingIso_naturality (literalOriginalNormalizationAChart_isPullback K) i
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x

/-- Base change on the actual A Cartesian square, as O_{Spec R}-modules. -/
def originalNormalizationAPushforwardRestrictIso :
    originalNormalizationAPushforwardRestricted K ≅
      originalNormalizationAPushforwardOnSpec K :=
  (Scheme.Modules.fullyFaithfulToPresheafOfModules
    (X := Spec (CommRingCat.of (AffineImageRing K)))).preimageIso
      (originalNormalizationAPushforwardPresheafIso K)

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationAPushforwardRestrictIso_hom_app
    (U : (Spec (CommRingCat.of (AffineImageRing K))).Opens)
    (x : Γ(literalOriginalAbsoluteNormalization K, (literalOriginalAbsoluteNormalizationToQ K) ⁻¹ᵁ
      originalNormalizationARefinedOpen K U)) :
    ((originalNormalizationAPushforwardRestrictIso K).hom.val.app (op U)).hom x =
      (originalNormalizationAPushforwardRingAppIso K U).hom x := by
  let E := Scheme.Modules.fullyFaithfulToPresheafOfModules
    (X := Spec (CommRingCat.of (AffineImageRing K)))
  let e := originalNormalizationAPushforwardPresheafIso K
  have h : (originalNormalizationAPushforwardRestrictIso K).hom.val = e.hom :=
    E.map_preimage e.hom
  have hx := DFunLike.congr_fun (congrArg (fun z => (z.app (op U)).hom) h) x
  refine hx.trans ?_
  change (originalNormalizationAPushforwardModuleAppIso K U).hom.hom x =
    (originalNormalizationAPushforwardRingAppIso K U).hom x
  rfl

end EPIPaperISexticProj
