import EPIPaperICommonCoarseOrdinaryTransitions

/-! I, §7.5. Ordinary generator of a horizontal ideal and the actual included coefficient after closed pullback. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}
variable {P : X.Modules}

section
/-! I, §7.5. The generator of a horizontal ideal off its support and its restriction to every smaller open. -/
open EPI.FastChain.Coarse
variable {Y : Scheme.{u}} (p : Y ⟶ X) {J T : Y.Opens}
open CategoryTheory.MonoidalCategory
variable {p} {I : X.IdealSheafData}

def onOrdinary (m : LineFrame M U) (a : T ≤ p ⁻¹ᵁ U) : OnFibre p M T :=
  ⟨fun _ y => ⟨U,a y,⟨m⟩⟩,m.over p a⟩

def idealOn (I : X.IdealSheafData) : IsoOn I.sheaf (𝟙_ X.Modules) I.support.compl :=
  let e := MapOn.ofHom I.sheafι I.support.compl
  let u : IsoOn I.sheaf (𝟙_ X.Modules) I.support.compl :=
    IsoOn.ofMap e (fun W h => by
      refine ⟨I.sheafι_app_injective W,fun z => ?_⟩
      have v : I.sections W = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ ((I.one_mem_sections_iff_le_support_compl W).mpr h) isUnit_one
      exact ⟨I.sectionMk z (by rw [v]; exact Submodule.mem_top),rfl⟩)
  u

def idealGenerator (I : X.IdealSheafData) : LineFrame I.sheaf I.support.compl :=
  lineFromIso (idealOn I).symm

theorem idealGenerator_one (I : X.IdealSheafData) :
    I.sheafι.app _ (idealGenerator I).section₀ = (1 : Γ(X,I.support.compl)) :=
  ((idealOn I).app le_rfl).apply_symm_apply (1 : Γ(X,I.support.compl))

theorem idealGenerator_res (i : V ⟶ I.support.compl) (z : Γ(I.sheaf,V)) :
    z = (show Γ(X,V) from I.sheafι.app V z) • ((idealGenerator I).restrict i).section₀ := by
  apply I.sheafι_app_injective V
  let y := (idealGenerator I).section₀
  erw [Hom.app_smul]
  have u : I.sheafι.app V ((idealGenerator I).restrict i).section₀ = (1 : Γ(X,V)) :=
    (Hom.naturality_apply I.sheafι i y).trans
      ((congrArg (shrink (𝟙_ X.Modules) i) (idealGenerator_one I)).trans
        (map_one (X.presheaf.map i.op).hom))
  rw [u]
  exact (mul_one (show Γ(X,V) from I.sheafι.app V z)).symm
end

section
/-! I, §7.5. The ordinary coefficient of an ideal section is its actual included function. -/
open EPI.FastChain.Coarse
variable {Y : Scheme.{u}} (p : Y ⟶ X) {J T : Y.Opens}
open CategoryTheory.MonoidalCategory
variable {p} {I : X.IdealSheafData}

def fibreIdeal (e : T ≤ p ⁻¹ᵁ I.support.compl) : OnFibre p I.sheaf T :=
  onOrdinary (idealGenerator _) e

theorem fibreIdeal_value (e : T ≤ p ⁻¹ᵁ I.support.compl)
    (h : J ≤ T) (k : J ≤ p ⁻¹ᵁ U) (t : Γ(I.sheaf,U)) :
    (fibreIdeal e).value h k t = p.appLE U J k (I.sheafι.app U t) := by
  let V := I.support.compl ⊓ U
  let l := (inf_le_left : V ≤ I.support.compl)
  let j := homOfLE (inf_le_right : V ≤ U)
  have v : J ≤ p ⁻¹ᵁ V := le_inf (h.trans e) k
  have z : (((idealGenerator I).restrict (homOfLE l)).over p v).section₀ =
      gen (fibreIdeal e).gen₀ h :=
    (over_narrow (h.trans e) (idealGenerator I) l v).trans
      (frame_over_restrict (idealGenerator I) e (homOfLE h)).symm
  refine ((fibreIdeal e).value_scaled h k j v z
    (idealGenerator_res (homOfLE l) (shrink I.sheaf j t))).trans ?_
  refine (congrArg (p.appLE V J v) (Hom.naturality_apply I.sheafι j t)).trans ?_
  exact ConcreteCategory.congr_hom (p.map_appLE v j.op) (I.sheafι.app U t)
end

end
end EPI.FastChain.Overlap
