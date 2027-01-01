import EPIPaperICommonNormalParameterVelocity093
import EPIPaperICommonNormalDiskGeometry093
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! Paper I, Section 2. The actual conormal comparison preserves linear terms of functions. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.LineExtension
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ExtRow
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open scoped AlgebraicGeometry
universe u
variable {X Z : Scheme.{u}}

section
/-! The composition comparison carries the linear section to the intrinsic restriction. -/
variable {Y : Scheme.{u}} (i : Z ⟶ Y) (k : Y ⟶ X)

theorem pulled_value (M : X.Modules) (s : Γ(M,⊤)) :
    ((Scheme.Modules.pullback k).obj M).unitHomEquivTop
      (pulledUnit k (M.unitHomEquivTop.symm s)) = k.pullbackSections M ⊤ s := by
  apply ((Scheme.Modules.pullback k).obj M).unitHomEquivTop.eq_symm_apply.mp
  exact (congrArg (fun a => a ≫ (Scheme.Modules.pullback k).map (M.unitHomEquivTop.symm s))
    (pullback_ε k)).trans (unitHomEquivTop_symm_pullbackSections k M s).symm

theorem pulled_through (I : X.IdealSheafData) (s : Γ(I.sheaf,⊤)) :
    pulledUnit (i ≫ k) (I.sheaf.unitHomEquivTop.symm s) ≫ compareIdeal i k I =
      pulledUnit i ((I.comap k).sheaf.unitHomEquivTop.symm
        ((I.pullbackSheafHom k).app ⊤ (k.pullbackSections I.sheaf ⊤ s))) := by
  apply ((Scheme.Modules.pullback i).obj (I.comap k).sheaf).unitHomEquivTop.injective
  erw [unitHomEquivTop_comp _ _ (compareIdeal i k I),pulled_value,pulled_value]
  unfold compareIdeal
  erw [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply]
  erw [k.pullbackSections_comp I.sheaf ⊤ i s,
    i.pullbackSections_naturality _ ⊤ (I.pullbackSheafHom k)]
end

section
/-! The image of the ideal section is the restricted scalar even across ideal identifications. -/
variable {Y : Scheme.{u}} (i : Z ⟶ Y) (k : Y ⟶ X)

theorem restricted_section (I : X.IdealSheafData) (t : Γ(X,⊤)) (z : t ∈ I.sections ⊤)
    (y : k.appTop t ∈ (I.comap k).sections ⊤) :
    (I.pullbackSheafHom k).app ⊤ (k.pullbackSections I.sheaf ⊤ (I.sectionMk t z)) =
      (I.comap k).sectionMk _ y := by
  apply (I.comap k).sheafι_app_injective
  rw [Scheme.IdealSheafData.sheafι_app_sectionMk]
  exact (TwoWeights.BridgeComparison.restrict_section k I (I.sectionMk t z)).trans
    (congrArg k.appTop (I.sheafι_app_sectionMk t z))

theorem pulled_eq_ideal {I J : Y.IdealSheafData} (h : I = J) (x : Γ(Y,⊤))
    (s : x ∈ I.sections ⊤) (r : x ∈ J.sections ⊤) :
    pulledUnit i (I.sheaf.unitHomEquivTop.symm (I.sectionMk x s)) ≫
      (Scheme.Modules.pullback i).map (eqToIso (congrArg (fun L : Y.IdealSheafData => L.sheaf) h)).hom =
    pulledUnit i (J.sheaf.unitHomEquivTop.symm (J.sectionMk x r)) := by
  subst J
  simp
end

section
/-! Trimming the ambient space respects the linear term of a given regular function. -/
variable {Y : Scheme.{u}} (i : Z ⟶ Y) (k : Y ⟶ X)

/-- Trimming the base modulo the square preserves the specified parameter. -/
theorem trim_linear [IsClosedImmersion i] [IsClosedImmersion k]
    (h : k.ker ≤ (i ≫ k).ker ^ 2) (t : Γ(X,⊤)) (z : (i ≫ k).appTop t = 0)
    (x : Γ(Y,⊤)) (w : i.appTop x = 0) (e : k.appTop t = x) :
    linearTerm (i ≫ k) t z ≫ (conormalTrim i k h).hom = linearTerm i x w := by
  subst x
  have eq := Scheme.Hom.comap_ker_comp_of_isClosedImmersion i k
  have m : k.appTop t ∈ ((i ≫ k).ker.comap k).sections ⊤ := by
    rw [eq]
    exact i.mem_ker_sections_iff.mpr w
  unfold linearTerm conormalTrim
  simp only [Iso.trans_hom,asIso_hom,Functor.mapIso_hom]
  rw [← Category.assoc,pulled_through,restricted_section k (i ≫ k).ker t _ m]
  exact pulled_eq_ideal i eq _ _ _
end

end
end EPI.Incidence.Coble.NormalPencil
