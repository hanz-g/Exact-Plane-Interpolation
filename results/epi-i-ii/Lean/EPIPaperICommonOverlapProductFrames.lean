import EPIPaperICommonOverlapLineGenerators

/-! I, §§7–8. Quasicoherent finite products, their frames and the diagonal transition for the entire direct sum of the lines. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}

section
/-! A finite product of quasicoherent modules is quasicoherent. Its section coordinates commute with restriction. -/
open CategoryTheory.Limits
variable (F : ι → X.Modules)

theorem product_quasi [Fintype ι] [∀ i, (F i).IsQuasicoherent] :
    (∏ᶜ F).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent.{u} X.ringCatSheaf).prop_of_iso
    ((biproduct.isoCoproduct F).symm ≪≫ biproduct.isoProduct F) inferInstance

local instance smallSections (W : X.Opens) : PreservesLimitsOfSize.{0,0} (sectionsFunctor W) :=
  preservesLimitsOfSize_shrink.{0,u,0,u} (sectionsFunctor W)

def components (W : X.Opens) :
    (sectionsFunctor W).obj (∏ᶜ F) ≃ₗ[Γ(X,W)] (∀ i, (sectionsFunctor W).obj (F i)) :=
  (PreservesProduct.iso (sectionsFunctor W) F ≪≫
    ModuleCat.piIsoPi (fun i => (sectionsFunctor W).obj (F i))).toLinearEquiv

theorem component (s : Γ(∏ᶜ F,W)) (i : ι) :
    components F W s i = (Pi.π F i).app W s := by
  let G := sectionsFunctor W
  let B := fun i => G.obj (F i)
  have z := ConcreteCategory.congr_hom
    (ModuleCat.piIsoPi_hom_ker_subtype B i) ((PreservesProduct.iso G F).hom s)
  refine z.trans ?_
  exact ConcreteCategory.congr_hom ((congrArg (· ≫ Pi.π B i)
    (PreservesProduct.iso_hom G F)).trans (piComparison_comp_π G F i)) s

theorem component_shrink (s : Γ(∏ᶜ F,W)) (j : V ⟶ W) (i : ι) :
    components F V ((∏ᶜ F).presheaf.map j.op s) i =
      (F i).presheaf.map j.op (components F W s i) := by
  rw [component,component]
  exact Hom.naturality_apply (Pi.π F i) j s
end

section
/-! Bases on the members of the cover from the line generators. No ordering of the summands is needed. -/
open CategoryTheory.Limits
variable {F : ι → X.Modules} [Fintype ι] [DecidableEq ι]

def assemble (a : ∀ i, LineFrame (F i) U) :
    (ι → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj (∏ᶜ F) :=
  (LinearEquiv.piCongrRight (fun i =>
    (show Γ(X,U) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj (F i) from (a i).synthesis))).trans
      (components F U).symm

def basis (a : ∀ i, LineFrame (F i) U) :
    Module.Basis ι Γ(X,U) ((sectionsFunctor U).obj (∏ᶜ F)) :=
  (Pi.basisFun Γ(X,U) ι).map (assemble a)

theorem show_basis (a : ∀ i, LineFrame (F i) U) (i j : ι) :
    components F U (basis a i) j = if j = i then (a j).section₀ else 0 := by
  rw [basis,Module.Basis.map_apply,assemble,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  change Pi.basisFun Γ(X,U) ι i j • (a j).section₀ = _
  by_cases w : j = i
  · subst j
    simp
  simp [Pi.basisFun_apply,w]
end

section
/-! Restricting the product basis and computing a diagonal transition by individual generators. -/
open CategoryTheory.Limits
variable {F : ι → X.Modules} [Fintype ι] [DecidableEq ι]

theorem restrict_basis (a : ∀ i, LineFrame (F i) U) (j : W ⟶ U) (i : ι) :
    shrink (∏ᶜ F) j (basis a i) = basis (fun i => (a i).restrict j) i := by
  apply (components F W).injective
  funext k
  change components F W ((∏ᶜ F).presheaf.map j.op (basis a i)) k = _
  erw [component_shrink F (basis a i) j k,show_basis,show_basis]
  split
  · rfl
  exact map_zero (ConcreteCategory.hom ((F k).presheaf.map j.op))

theorem multiple_basis (a b : ∀ i, LineFrame (F i) U) (r : ι → Γ(X,U))
    (e : ∀ i, (b i).section₀ = r i • (a i).section₀) (i : ι) :
    basis b i = r i • basis a i := by
  apply (components F U).injective
  rw [_root_.map_smul]
  funext k
  rw [Pi.smul_apply,show_basis,show_basis]
  split
  · subst k
    exact e i
  have e₀ : r i • (0:Γ(F k,U)) = 0 := by simp
  exact e₀.symm

theorem restrict_transition (a : ∀ i, LineFrame (F i) U) (b : ∀ i, LineFrame (F i) O)
    (r : ι → Γ(X,W)) (p : W ⟶ U) (q : W ⟶ O)
    (e : ∀ i, (F i).presheaf.map q.op (b i).section₀ =
      r i • (F i).presheaf.map p.op (a i).section₀) (i : ι) :
    shrink (∏ᶜ F) q (basis b i) = r i • shrink (∏ᶜ F) p (basis a i) := by
  rw [restrict_basis,restrict_basis]
  exact multiple_basis _ _ r e i
end

end
end EPI.FastChain.Overlap
