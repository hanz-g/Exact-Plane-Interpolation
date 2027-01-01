import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Pullback.Basic
import EPIPaperICommonSymmetricPullFrame
import EPIPaperICommonSymmetricOnGlobals
import EPIPaperICommonSpecializationRay
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import EPIPaperICommonChainActualJet
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-! I, A. Base change of twisted symmetric powers, adapted pairs and weighted tests on affine fibre charts. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! Read the canonical pullback of a symmetric power on actual affine sections over any change of scalars. -/
abbrev sectionMap (V : X.Modules) (U : X.Opens) :
    (sectionsFunctor U).obj V →ₛₗ[(g.app U).hom]
      (sectionsFunctor (g ⁻¹ᵁ U)).obj ((pullback g).obj V) :=
  (ModuleCat.semilinearMapAddEquiv (g.app U).hom _ _).symm
    (((pullbackPushforwardAdjunction g).unit.app V).val.app (op U))

theorem sectionMap_apply (x : Γ(V,U)) :
    sectionMap g V U x = g.pullbackSections V U x := rfl

set_option maxRecDepth 3000 in
theorem symmetric_fibre [V.IsQuasicoherent] (h : IsAffineOpen U) (k : IsAffineOpen (g ⁻¹ᵁ U))
    (x : ((sectionsFunctor U).obj V).symmetricPower m) :
    ((pullbackSymmetricPowerComparison g m).app V).app (g ⁻¹ᵁ U)
      (g.pullbackSections (symPow V m) U ((V.symmetricPowerSectionsIso h m).hom x)) =
    (((pullback g).obj V).symmetricPowerSectionsIso k m).hom
      (homogeneousSubmoduleMapₛₗ (sectionMap g V U) m x) := by
  erw [V.symmetricPowerSectionsIso_hom_apply h m x,
    ((pullback g).obj V).symmetricPowerSectionsIso_hom_apply k m
      (homogeneousSubmoduleMapₛₗ (sectionMap g V U) m x)]
  exact SheafOfModules.pullbackSymmetricPowerComparison_app_val_app_unit
    (pullbackPushforwardAdjunction g) m V (op U) x
end

section
/-! Pull back the line twist and symmetric power together, in the prescribed local frames. -/
open EPI.NativeSymmetricLineGlobalFilteredDivision

def twistedComparison (V T : X.Modules) (m : ℕ) :
    (pullback g).obj (symPow V m ⊗ T) ≅
      symPow ((pullback g).obj V) m ⊗ (pullback g).obj T :=
  (Functor.Monoidal.μIso (pullback g) (symPow V m) T).symm ≪≫
    (tensorRight ((pullback g).obj T)).mapIso
      (asIso ((pullbackSymmetricPowerComparison g m).app V))

theorem right_fibre (M : X.Modules) (e : Γ(T,U)) (z : Γ(M,U)) :
    ((Functor.Monoidal.μIso (pullback g) M T).inv).app (g ⁻¹ᵁ U)
      (g.pullbackSections (M ⊗ T) U (tmulRight M e z)) =
    tmulRight ((pullback g).obj M) (g.pullbackSections T U e)
      (g.pullbackSections M U z) := by
  rw [tmulRight_apply,tmulRight_apply]
  exact g.δ_app_pullbackSections_μ M U T z e

set_option maxRecDepth 3000 in
theorem frame_fibre [V.IsQuasicoherent] (h : IsAffineOpen U)
    (k : IsAffineOpen (g ⁻¹ᵁ U)) (e : LineFrame T U)
    (x : ((sectionsFunctor U).obj V).symmetricPower m) :
    (twistedComparison g V T m).hom.app (g ⁻¹ᵁ U)
      (g.pullbackSections (symPow V m ⊗ T) U (frame V h e m x)) =
    frame ((pullback g).obj V) k (e.onPreimage g) m
      (homogeneousSubmoduleMapₛₗ (sectionMap g V U) m x) := by
  rw [frame_eq,frame_eq,twistedComparison,Iso.trans_hom,Hom.comp_app,
    ConcreteCategory.comp_apply,Iso.symm_hom,right_fibre]
  change (((pullbackSymmetricPowerComparison g m).app V) ▷ (pullback g).obj T).app
    (g ⁻¹ᵁ U) _ = _
  erw [whiskerRight_app_tmulRight,symmetric_fibre g h k x]
  rfl
end

section
/-! A basis on an affine open gives an honest basis over the inverse image if this is affine. The coefficient map is entrywise ring pullback. -/
variable [V.IsQuasicoherent]

set_option maxRecDepth 3000 in
theorem pair_fibre (h : IsAffineOpen U) (k : IsAffineOpen (g ⁻¹ᵁ U)) (b : Pair V U) :
    ∃ c : Pair ((pullback g).obj V) (g ⁻¹ᵁ U), ∀ i, sectionMap g V U (b i) = c i := by
  let D := g ⁻¹ᵁ U
  let W := (pullback g).obj V
  let : Algebra Γ(X,U) Γ(Y,D) := (g.app U).hom.toAlgebra
  let : Module Γ(X,U) Γ(W,D) := Module.compHom _ (algebraMap Γ(X,U) Γ(Y,D))
  have : IsScalarTower Γ(X,U) Γ(Y,D) Γ(W,D) := .of_algebraMap_smul fun _ _ => rfl
  let f : Γ(V,U) →ₗ[Γ(X,U)] Γ(W,D) :=
    { toFun := g.pullbackSections V U
      map_add' := map_add _
      map_smul' := (g.pullbackSections V U).map_smulₛₗ }
  have a : IsBaseChange Γ(Y,D) f := IsBaseChange.of_equiv
    (g.pullbackSectionsEquiv V h k) (g.pullbackSectionsEquiv_one_tmul V h k)
  let b₀ : Module.Basis Bool Γ(X,U) Γ(V,U) := b
  let c₀ : Module.Basis Bool Γ(Y,D) Γ(W,D) := a.basis b₀
  have hc (i : Bool) : f (b₀ i) = c₀ i := (a.basis_apply b₀ i).symm
  exact ⟨c₀,hc⟩

set_option maxRecDepth 3000 in
theorem form_fibre (h : IsAffineOpen U) (k : IsAffineOpen (g ⁻¹ᵁ U)) (b : Pair V U)
    (c : Pair ((pullback g).obj V) (g ⁻¹ᵁ U)) (bc : ∀ i, sectionMap g V U (b i) = c i)
    (l : LineFrame T U) (v : Fin (m+1) → Γ(X,U)) :
    (twistedComparison g V T m).hom.app (g ⁻¹ᵁ U)
      (g.pullbackSections (symPow V m ⊗ T) U (localForm h b l m v)) =
      localForm k c (l.onPreimage g) m ((g.app U).hom ∘ v) := by
  have e : homogeneousSubmoduleMapₛₗ (sectionMap g V U) m (write b m v) =
      write c m ((g.app U).hom ∘ v) := by
    apply Subtype.ext
    rw [map_val,bc,bc,write_val]
  change _ = frame _ k (l.onPreimage g) m (write c m _)
  rw [← e]
  exact frame_fibre g h k l (write b m v)
end

section
/-! A twisted symmetric global section has exactly the pulled-back coefficients on each affine chart with affine inverse image. -/
def fibreSection (s : Γ(symPow V m ⊗ T,⊤)) :
    Γ(symPow ((pullback g).obj V) m ⊗ (pullback g).obj T,⊤) :=
  (twistedComparison g V T m).hom.app ⊤ (g.pullbackSections (symPow V m ⊗ T) ⊤ s)

set_option maxRecDepth 3000 in
theorem fibreSection_rest (s : Γ(symPow V m ⊗ T,⊤)) :
    (symPow ((pullback g).obj V) m ⊗ (pullback g).obj T).presheaf.map (g ⁻¹ᵁ U).leTop.op
      (fibreSection g s) =
    (twistedComparison g V T m).hom.app (g ⁻¹ᵁ U)
      (g.pullbackSections (symPow V m ⊗ T) U ((symPow V m ⊗ T).presheaf.map U.leTop.op s)) := by
  rw [← g.pullbackSections_restrict]
  exact (Hom.naturality_apply (twistedComparison g V T m).hom
    ((TopologicalSpace.Opens.map g.base).map U.leTop)
    (g.pullbackSections (symPow V m ⊗ T) ⊤ s)).symm

set_option maxRecDepth 3000 in
theorem coords_fibre [V.IsQuasicoherent] (h : IsAffineOpen U)
    (k : IsAffineOpen (g ⁻¹ᵁ U)) (b : Pair V U)
    (c : Pair ((pullback g).obj V) (g ⁻¹ᵁ U)) (bc : ∀ i, sectionMap g V U (b i) = c i)
    (l : LineFrame T U) (s : Γ(symPow V m ⊗ T,⊤)) :
    coords k c (l.onPreimage g) (fibreSection g s) =
      (g.app U).hom ∘ coords h b l s := by
  apply (LinearEquiv.symm_apply_eq (localForm k c (l.onPreimage g) m)).mpr
  rw [fibreSection_rest]
  have v : localForm h b l m (coords h b l s) = (symPow V m ⊗ T).presheaf.map U.leTop.op s :=
    (localForm h b l m).apply_symm_apply _
  rw [← v]
  exact form_fibre g h k b c bc l _
end

section
/-! Pullback preserves an adapted pair, even if the base change is not flat. The kernel condition follows from the two images of the basis. -/
variable {D W : X.Modules} {j : D ⟶ V} {q : V ⟶ W}
    {e : LineFrame D U} {b : Pair V U}

theorem adapted_of_basis (w : LineFrame W U)
    (a : j.app U e.section₀ = b false) (z : q.app U (b false) = 0)
    (d : q.app U (b true) = w.section₀) : Adapted j q e b := by
  let Q := ((sectionsFunctor U).map q).hom
  have h₀ : Q (b false) = 0 := z
  have h₁ : Q (b true) = w.section₀ := d
  refine ⟨a,⟨w,d⟩,?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := w.at_self.surjective y
    refine ⟨x • b true,?_⟩
    change Q _ = _
    rw [Q.map_smul,h₁]
    exact hx
  apply le_antisymm
  · intro x hx
    have r := b.sum_repr x
    rw [Fintype.sum_bool] at r
    have v := congrArg Q r
    have hz : Q x = 0 := hx
    rw [map_add,Q.map_smul,Q.map_smul,h₀,h₁,hz,smul_zero,add_zero] at v
    have hv : b.repr x true = 0 := w.at_self.injective (v.trans (zero_smul _ _).symm)
    rw [hv,zero_smul,zero_add] at r
    exact Submodule.mem_span_singleton.mpr ⟨_,r⟩
  rw [Submodule.span_singleton_le_iff_mem]
  exact h₀

theorem Adapted.fibre (a : Adapted j q e b) {c : Pair ((pullback g).obj V) (g ⁻¹ᵁ U)}
    (bc : ∀ i, sectionMap g V U (b i) = c i) :
    Adapted ((pullback g).map j) ((pullback g).map q) (e.onPreimage g) c := by
  obtain ⟨w,hw⟩ := a.projects
  have h : q.app U (b false) = 0 :=
    a.kernel.ge (Submodule.subset_span rfl)
  refine adapted_of_basis (w.onPreimage g) ?_ ?_ ?_
  · exact (g.pullbackSections_naturality D U j e.section₀).trans
      (by rw [a.includes]; exact bc false)
  · rw [← bc]
    exact (g.pullbackSections_naturality V U q (b false)).trans (by rw [h,map_zero])
  rw [← bc]
  exact (g.pullbackSections_naturality V U q (b true)).trans
    (congrArg (g.pullbackSections W U) hw)
end

section
/-! The horizontal ideal and the entire weighted flag on an affine fibre chart. -/
variable {D W : X.Modules} {j : D ⟶ V} {q : V ⟶ W}
    {e : LineFrame D U} {b : Pair V U}
variable {I : X.IdealSheafData} {w : ℕ → ℕ} {t : Γ(X,U)}

theorem ideal_on_fibre (h : IsAffineOpen U) (k : IsAffineOpen (g ⁻¹ᵁ U))
    (ht : I.ideal ⟨U,h⟩ = Ideal.span {t}) :
    (I.comap g).ideal ⟨g ⁻¹ᵁ U,k⟩ = Ideal.span {(g.app U).hom t} := by
  rw [Scheme.IdealSheafData.ideal_comap_of_le I g ⟨U,h⟩ _ le_rfl,ht,Ideal.map_span,
    Set.image_singleton]
  simp only [Scheme.Hom.appLE_eq_app]

set_option maxRecDepth 3000 in
theorem generic_flag [V.IsQuasicoherent] (h : IsAffineOpen U)
    (k : IsAffineOpen (g ⁻¹ᵁ U)) (ht : I.ideal ⟨U,h⟩ = Ideal.span {t})
    (a : Adapted j q e b) (l : LineFrame T U) (s : Γ(symPow V m ⊗ T,⊤))
    (allow : Allowed ((pullback g).map j) ((pullback g).map q) (I.comap g) w
      (fibreSection g s)) :
    (g.app U).hom ∘ coords h b l s ∈ flag (Ideal.span {(g.app U).hom t}) w m := by
  obtain ⟨c,bc⟩ := pair_fibre g h k b
  have u := allow _ k (e.onPreimage g) c (Adapted.fibre g a bc) (l.onPreimage g)
  rw [coords_fibre g h k b c bc,ideal_on_fibre g h k ht] at u
  exact u
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
