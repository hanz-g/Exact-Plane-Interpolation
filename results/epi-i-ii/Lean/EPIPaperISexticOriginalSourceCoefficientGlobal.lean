import EPIPaperISexticOriginalAbsoluteNormalizationSourceGlobal
import EPIPaperISexticOriginalY0CoefficientSection

/-! The true source coefficient section and its agreement with coefficient
pullback from the original sextic. A nonempty actual open chart detects
global sections on the actual integral binary Proj. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite HomogeneousLocalization
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

def originalBinaryProjCoefficientStructure :
    Proj (grade K) ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero (grade K) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (grade K 0)))

def originalBinaryProjCoefficientSections :
    CommRingCat.of K ⟶ Γ(Proj (grade K), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (originalBinaryProjCoefficientStructure K).appTop

private theorem originalBinaryProjAway_overCoeff
    {r : Poly K} {d : ℕ} (hr : r ∈ grade K d) (hd : 0 < d) :
    Proj.awayι (grade K) r hr hd ≫ originalBinaryProjCoefficientStructure K =
      Spec.map (CommRingCat.ofHom (algebraMap K (Away (grade K) r))) := by
  unfold originalBinaryProjCoefficientStructure
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem originalIntegralGlobalRead_injective {P X : Scheme.{u}} [IsIntegral P]
    (f : X ⟶ P) [IsOpenImmersion f] (x : X) : Function.Injective f.appTop := by
  let hx : f x ∈ (⊤ : P.Opens) := Set.mem_univ _
  intro a b h
  apply germ_injective_of_isIntegral P (f x) hx
  apply (ConcreteCategory.bijective_of_isIso (f.stalkMap x)).1
  exact (f.germ_stalkMap_apply ⊤ x hx a).trans
    ((congrArg (fun c => X.presheaf.germ (f ⁻¹ᵁ ⊤) x hx c) h).trans
      (f.germ_stalkMap_apply ⊤ x hx b).symm)

set_option backward.isDefEq.respectTransparency false in
theorem originalBinaryProjSourceChartX_appTop_injective :
    Function.Injective (literalOriginalSourceStandardInclusion K 0).appTop := by
  let B := Std K (Fin 2) (0 : Fin 2)
  let e := (literalOriginalSourceXIso K).symm
  let _ : IsDomain B := Function.Injective.isDomain e.toRingHom e.injective
  let x : Spec (CommRingCat.of B) := (⊥ : PrimeSpectrum B)
  exact originalIntegralGlobalRead_injective (literalOriginalSourceStandardInclusion K 0) x

set_option backward.isDefEq.respectTransparency false in
theorem originalBinaryProjCoefficientSections_readX :
    originalBinaryProjCoefficientSections K ≫
      ((literalOriginalSourceStandardInclusion K 0).appTop ≫ (Scheme.ΓSpecIso _).hom) =
        CommRingCat.ofHom (algebraMap K (Std K (Fin 2) (0 : Fin 2))) := by
  let j := literalOriginalSourceStandardInclusion K 0
  let k := originalBinaryProjCoefficientStructure K
  let a := CommRingCat.ofHom (algebraMap K (Std K (Fin 2) (0 : Fin 2)))
  let e := Scheme.ΓSpecIso (CommRingCat.of K)
  let d := Scheme.ΓSpecIso (CommRingCat.of (Std K (Fin 2) (0 : Fin 2)))
  have hg : j ≫ k = Spec.map a := originalBinaryProjAway_overCoeff K
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K (0 : Fin 2)))
    Nat.zero_lt_one
  have hΓ : k.appTop ≫ j.appTop = (Spec.map a).appTop :=
    (Scheme.Hom.comp_appTop j k).symm.trans (congrArg (fun z => z.appTop) hg)
  change (e.inv ≫ k.appTop) ≫ (j.appTop ≫ d.hom) = a
  rw [Category.assoc, ← Category.assoc k.appTop j.appTop d.hom, hΓ, Scheme.ΓSpecIso_naturality]
  change e.inv ≫ (e.hom ≫ a) = a
  exact (Category.assoc e.inv e.hom a).symm.trans
    ((congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => f ≫ a)
      e.inv_hom_id).trans (Category.id_comp a))

set_option backward.isDefEq.respectTransparency false in
private theorem originalBinaryProjSourceA_sameCoeff :
    literalSourceChartInclusion K 0 ≫
        (literalSexticOriginalToQuotient K ≫ originalY0CoefficientStructure K) =
      literalSourceChartInclusion K 0 ≫ originalBinaryProjCoefficientStructure K := by
  let s : Spec (CommRingCat.of (SrcA K)) ⟶ Proj (grade K) := literalSourceChartInclusion K 0
  let p := literalSexticOriginalToQuotient K
  let QK := originalY0CoefficientStructure K
  let j := originalY0SpecInclusion K
  let g := CommRingCat.ofHom (actualImageFactorRing K)
  let a := CommRingCat.ofHom (algebraMap K (AffineImageRing K))
  let b := CommRingCat.ofHom (algebraMap K (SrcA K))
  have hs : s ≫ p = Spec.map g ≫ j :=
    (literalSexticOriginalToQuotient_chart K 0).trans (literalOriginalQ_A_chartArrow K)
  have ha : a ≫ g = b := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change actualImageFactorRing K
      (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.C c)) = algebraMap K (SrcA K) c
    exact (RingHom.congr_fun (actualImageFactorRing_comp K) (MvPolynomial.C c)).trans
      ((affinePlaneMap K).commutes c)
  have hnative : s ≫ originalBinaryProjCoefficientStructure K = Spec.map b :=
    originalBinaryProjAway_overCoeff K (forms_grade K 0) (by decide : 0 < (6 : ℕ))
  calc
    s ≫ (p ≫ QK) = (s ≫ p) ≫ QK := (Category.assoc _ _ _).symm
    _ = (Spec.map g ≫ j) ≫ QK := congrArg (fun z => z ≫ QK) hs
    _ = Spec.map g ≫ (j ≫ QK) := Category.assoc _ _ _
    _ = Spec.map g ≫ Spec.map a := congrArg (fun z => Spec.map g ≫ z)
      (originalY0SpecInclusion_overCoeff K)
    _ = Spec.map (a ≫ g) := (Spec.map_comp a g).symm
    _ = Spec.map b := congrArg (fun z : CommRingCat.of K ⟶ CommRingCat.of (SrcA K) =>
      Spec.map z) ha
    _ = _ := hnative.symm

set_option backward.isDefEq.respectTransparency false in
theorem originalBinaryProjCoefficientSections_fromQ :
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (originalY0CoefficientStructure K).appTop) ≫
        (literalSexticOriginalToQuotient K).appTop = originalBinaryProjCoefficientSections K := by
  let s : Spec (CommRingCat.of (SrcA K)) ⟶ Proj (grade K) := literalSourceChartInclusion K 0
  let p := literalSexticOriginalToQuotient K
  let QK := originalY0CoefficientStructure K
  let PK := originalBinaryProjCoefficientStructure K
  let e := Scheme.ΓSpecIso (CommRingCat.of K)
  let _ : IsOpenImmersion s := literalSourceChartInclusion_isOpenImmersion K 0
  have hΓ : (QK.appTop ≫ p.appTop) ≫ s.appTop = PK.appTop ≫ s.appTop := by
    calc
      _ = (p ≫ QK).appTop ≫ s.appTop :=
        congrArg (fun z => z ≫ s.appTop) (Scheme.Hom.comp_appTop p QK).symm
      _ = (s ≫ (p ≫ QK)).appTop := (Scheme.Hom.comp_appTop s (p ≫ QK)).symm
      _ = (s ≫ PK).appTop :=
        congrArg (fun z => z.appTop) (originalBinaryProjSourceA_sameCoeff K)
      _ = _ := Scheme.Hom.comp_appTop s PK
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  apply originalIntegralGlobalRead_injective s (literalOriginalSourceAZero K)
  change s.appTop (p.appTop (QK.appTop (e.inv c))) = s.appTop (PK.appTop (e.inv c))
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hΓ) (e.inv c)

end EPIPaperISexticProj
