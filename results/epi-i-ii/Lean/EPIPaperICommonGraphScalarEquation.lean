import EPIPaperICommonGraphCartierRow
import EPIPaperICommonChainGraphFrame
import EPIPaperICommonSymmetricMatchedToArrows

/-! The scalar congruence on the doubled divisor characterizes actual pairs of sections. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {I J : X.IdealSheafData} {B D L N M : InvertibleSheaf X}

section
/-! Multiplication by the actual coefficient on the doubled Cartier subscheme. -/
variable {W : X.Modules} (e : onCut J N ≅ onCut J L) {g : Γ(J.subscheme,⊤)}

def onGraph (w : Γ(J.subscheme,⊤)) (hg : IsUnit g) :
    onCut J N ⟶ onCut J L :=
  e.hom ≫ (onCut J L).globalSectionsSmul (multiplier w hg)

theorem onGraph_section (w : Γ(J.subscheme,⊤)) (hg : IsUnit g)
    (s : Γ(onCut J N,⊤)) :
    (onGraph e w hg).app ⊤ s = multiplier w hg • e.hom.app ⊤ s := by
  rw [onGraph,Hom.comp_app]
  exact globalSectionsSmul_app_top_apply _ _ _

theorem onGraph_equation (w : Γ(J.subscheme,⊤)) (hg : IsUnit g)
    (s : Γ(onCut J N,⊤)) (y : Γ(onCut J L,⊤)) :
    y = (onGraph e w hg).app ⊤ s ↔ g • y = (w-g) • e.hom.app ⊤ s := by
  rw [onGraph_section,← multiplier_spec w hg,mul_smul]
  refine ⟨fun u => congrArg (g • ·) u,fun u => ?_⟩
  have h := congrArg ((↑(hg.unit⁻¹):Γ(J.subscheme,⊤)) • ·) u
  simpa only [← mul_smul,← mul_assoc,one_mul,show ↑(hg.unit⁻¹)*g = (1:Γ(J.subscheme,⊤)) from hg.unit.inv_val,
    one_smul] using h

theorem multiplier_invertible (w : Γ(J.subscheme,⊤)) (hg : IsUnit g) (hw : w^2=0) :
    IsUnit (multiplier w hg) := by
  refine IsUnit.of_mul_eq_one (-(1+w*(↑hg.unit⁻¹:Γ(J.subscheme,⊤)))) ?_
  unfold multiplier
  linear_combination -(↑hg.unit⁻¹:Γ(J.subscheme,⊤))^2 * hw
end

section
/-! Generators on any common neighbourhood give honest trivializations on the doubled subscheme. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {V W : X.Modules}

def topIso [V.IsQuasicoherent] (e : LineFrame V ⊤) :
    𝟙_ X.Modules ≅ V := by
  let φ : 𝟙_ X.Modules ⟶ V := V.unitHomEquivTop.symm e.section₀
  have cover : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
    intro x
    obtain ⟨U,h,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ (⊤ : X.Opens) from trivial)
    exact ⟨U,h,hx⟩
  choose U hu hm using cover
  have ht : ⨆ i, U i = ⊤ := top_unique fun x _ =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hm x⟩
  have i : IsIso φ := by
    apply Hom.isIso_of_bijective_app φ hu ht
    intro x
    have z : (fun r : Γ(X,U x) => φ.app (U x) r) =
        fun r : Γ(X,U x) => r • V.presheaf.map (U x).leTop.op e.section₀ :=
      funext (V.unitHomEquivTop_symm_val_app _ _)
    change Function.Bijective (fun r : Γ(X,U x) => φ.app (U x) r)
    rw [z]
    exact e.frame _ _
  exact asIso φ

theorem topIso_one [V.IsQuasicoherent] (e : LineFrame V ⊤) :
    (topIso e).hom.app ⊤ (1 : Γ(X,⊤)) = e.section₀ :=
  V.unitHomEquivTop.apply_symm_apply _

def identify [V.IsQuasicoherent] [W.IsQuasicoherent]
    (a : LineFrame V ⊤) (b : LineFrame W ⊤) : V ≅ W :=
  (topIso a).symm ≪≫ topIso b

theorem identify_one [V.IsQuasicoherent] [W.IsQuasicoherent]
    (a : LineFrame V ⊤) (b : LineFrame W ⊤) :
    (identify a b).hom.app ⊤ a.section₀ = b.section₀ := by
  conv_lhs => arg 2; rw [← topIso_one a]
  change (((topIso a).hom ≫ (identify a b).hom).app ⊤ (1 : Γ(X,⊤))) = _
  rw [identify,Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc,topIso_one]
end

section
/-! Equality of restrictions to the actual closed subscheme can be tested on the pulled global generators. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {V W : X.Modules}

variable {Y : Scheme.{u}} (j : Y ⟶ X)

def sectionAt (j : Y ⟶ X) {V : X.Modules} (s : Γ(V,⊤)) :=
  j.pullbackSectionsLE V ⊤ ⊤ j.preimage_top.ge s

theorem onSection (s : Γ(V,⊤)) :
    ((Scheme.Modules.pullback j).map (arrowOf V s)).app ⊤
      ((unitFrame ⊤).over j j.preimage_top.ge).section₀ = sectionAt j s := by
  rw [LineFrame.over_eq]
  exact (j.pullbackSectionsLE_naturality _ _ _ _ (arrowOf V s) (1:Γ(X,⊤))).trans
    (congrArg (sectionAt j) (value_arrow V s))

theorem from_frame (e : LineFrame V ⊤) (a b : V ⟶ W) :
    a=b ↔ a.app ⊤ e.section₀ = b.app ⊤ e.section₀ := by
  refine ⟨fun h => by rw [h],fun h => sub_eq_zero.mp ?_⟩
  apply frame_kills e le_rfl
  exact sub_eq_zero.mpr h

theorem compare_section (s : Γ(V,⊤)) (t : Γ(W,⊤))
    (f : (Scheme.Modules.pullback j).obj V ⟶ (Scheme.Modules.pullback j).obj W) :
    (Scheme.Modules.pullback j).map (arrowOf W t) =
       (Scheme.Modules.pullback j).map (arrowOf V s) ≫ f ↔
       sectionAt j t = f.app ⊤ (sectionAt j s) := by
  rw [from_frame ((unitFrame ⊤).over j j.preimage_top.ge),onSection]
  rw [← onSection j s]
  rfl
end

section
/-! Sectionwise lifting with both projections fixed, including the nilpotent layers of the conductor. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {V W : X.Modules}

variable (c : I.IsEffectiveCartier)
  (f : onCut (I*I) (posLine c B) ⟶ onCut (I*I) (posLine c D))

theorem projected_arrow {V W : X.Modules} (a : V ⟶ W)
    (s : Γ(V,⊤)) (t : Γ(W,⊤)) :
    arrowOf V s ≫ a = arrowOf W t ↔ a.app ⊤ s = t := by
  refine W.unitHomEquivTop.injective.eq_iff.symm.trans ?_
  change a.app ⊤ ((arrowOf V s).app ⊤ (1:Γ(X,⊤))) =
    (arrowOf W t).app ⊤ (1:Γ(X,⊤)) ↔ _
  rw [value_arrow,value_arrow]

theorem lift_sections (x : Γ((posLine c B).obj,⊤)) (y : Γ((posLine c D).obj,⊤)) :
    (∃! e : Γ((prescribedRow c D B f).E,⊤),
      (prescribedRow c D B f).p.app ⊤ e = x ∧ (projectionD c f).app ⊤ e = y) ↔
    sectionAt (I*I).subschemeι y = f.app ⊤ (sectionAt (I*I).subschemeι x) := by
  rw [← compare_section,← prescribed_relation]
  let U := (prescribedRow c D B f).E
  let E := U.unitHomEquivTop
  constructor
  · rintro ⟨e,⟨a,b⟩,h⟩
    refine ⟨arrowOf _ e,⟨(projected_arrow ..).mpr a,(projected_arrow ..).mpr b⟩,?_⟩
    intro z hz
    obtain ⟨v,rfl⟩ := E.symm.surjective z
    exact congrArg E.symm (h v ⟨(projected_arrow ..).mp hz.1,(projected_arrow ..).mp hz.2⟩)
  rintro ⟨e,⟨a,b⟩,h⟩
  obtain ⟨v,rfl⟩ := E.symm.surjective e
  refine ⟨v,⟨(projected_arrow ..).mp a,(projected_arrow ..).mp b⟩,?_⟩
  intro z hz
  exact E.symm.injective (h (arrowOf _ z)
    ⟨(projected_arrow ..).mpr hz.1,(projected_arrow ..).mpr hz.2⟩)
end

section
/-! Over the whole thickening, identify the two twisted lines by frames on a common open neighbourhood. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {V W : X.Modules}

variable {U : X.Opens} (h : ⊤ ≤ J.subschemeι ⁻¹ᵁ U)
  (a : LineFrame N.obj U) (b : LineFrame L.obj U)

def localFrame (h : ⊤ ≤ J.subschemeι ⁻¹ᵁ U) (a : LineFrame N.obj U) :
    LineFrame (onCut J N) ⊤ :=
  a.over J.subschemeι h

def commonIso : onCut J N ≅ onCut J L :=
  identify (localFrame h a) (localFrame h b)

theorem common_generator :
    (commonIso h a b).hom.app ⊤ (localFrame h a).section₀ =
      (localFrame h b).section₀ :=
  identify_one _ _

theorem scale_inj (e : LineFrame V ⊤) (x y : Γ(X,⊤)) :
    x • e.section₀ = y • e.section₀ ↔ x = y := by
  have h := (e.frame ⊤ (𝟙 _)).injective.eq_iff (a:=x) (b:=y)
  have hz : V.presheaf.map (𝟙 (⊤:X.Opens)).op e.section₀ = e.section₀ :=
    ConcreteCategory.congr_hom (V.presheaf.map_id _) _
  simpa only [hz] using h

theorem graph_coeff {g : Γ(J.subscheme,⊤)} (w : Γ(J.subscheme,⊤)) (hg : IsUnit g)
    (x y : Γ(J.subscheme,⊤)) :
    y • (localFrame h b).section₀ =
      (onGraph (commonIso h a b) w hg).app ⊤ (x • (localFrame h a).section₀) ↔
    g*y = (w-g)*x := by
  rw [onGraph_equation]
  have s : (commonIso h a b).hom.app ⊤ (x • (localFrame h a).section₀) =
      x • (commonIso h a b).hom.app ⊤ (localFrame h a).section₀ :=
    (((sectionsFunctor ⊤).map (commonIso h a b).hom).hom.map_smul _ _)
  rw [s,common_generator,← mul_smul,← mul_smul,scale_inj]
end

section
/-! The exact test on a pair of sections is one equality in the ring of the doubled divisor. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {V W : X.Modules}

variable {U : X.Opens} (c : I.IsEffectiveCartier)
  (h : ⊤ ≤ (I*I).subschemeι ⁻¹ᵁ U)
  (a : LineFrame (posLine c B).obj U) (b : LineFrame (posLine c D).obj U)
  {g : Γ((I*I).subscheme, ⊤)} (w : Γ((I*I).subscheme, ⊤)) (hg : IsUnit g)

def readAt (e : LineFrame V ⊤) (s : Γ(V,⊤)) :=
  ((e.frame ⊤ (𝟙 _)).surjective s).choose

theorem readAt_spec (e : LineFrame V ⊤) (s : Γ(V,⊤)) :
    readAt e s • e.section₀ = s := by
  have hz : V.presheaf.map (𝟙 (⊤:X.Opens)).op e.section₀ = e.section₀ :=
    ConcreteCategory.congr_hom (V.presheaf.map_id _) _
  simpa only [readAt,hz] using ((e.frame ⊤ (𝟙 _)).surjective s).choose_spec

def graphTest (x : Γ((posLine c B).obj,⊤)) (y : Γ((posLine c D).obj,⊤)) :=
  g * readAt (localFrame h b) (sectionAt (I*I).subschemeι y) =
    (w-g)*readAt (localFrame h a) (sectionAt (I*I).subschemeι x)

theorem graph_test (x : Γ((posLine c B).obj,⊤)) (y : Γ((posLine c D).obj,⊤)) :
    (∃! r : Γ((prescribedRow c D B (onGraph (commonIso h a b) w hg)).E,⊤),
      (prescribedRow c D B (onGraph (commonIso h a b) w hg)).p.app ⊤ r = x ∧
      (projectionD c (onGraph (commonIso h a b) w hg)).app ⊤ r = y) ↔
      graphTest c h a b (g:=g) w x y := by
  rw [lift_sections,graphTest,← graph_coeff h a b w hg,readAt_spec,readAt_spec]
end

end
end EPI.FastChain
