import EPIPaperICommonOverlapCoarsePowers

/-! I, §7.5. Base change of the product, its column coordinates and its full transition. -/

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
/-! I, §7.5. Pull the finite product and its coordinate vectors, retaining the projections. -/
open CategoryTheory.Limits
variable {Y : Scheme.{u}} (p : Y ⟶ X)
variable [Fintype ι] {F : ι → X.Modules} (a : ∀ i, LineFrame (F i) U)

abbrev pulled (F : ι → X.Modules) (i : ι) := (Scheme.Modules.pullback p).obj (F i)

def pullProduct (F : ι → X.Modules) :
    (Scheme.Modules.pullback p).obj (∏ᶜ F) ≅ ∏ᶜ (pulled p F) :=
  PreservesProduct.iso (Scheme.Modules.pullback p) F

theorem pull_component (z : Γ(∏ᶜ F,W)) (i : ι) :
    components (pulled p F) (p ⁻¹ᵁ W) ((pullProduct p F).hom.app (p ⁻¹ᵁ W)
      (p.pullbackSections (∏ᶜ F) W z)) i =
    p.pullbackSections (F i) W (components F W z i) := by
  have k : (pullProduct p F).hom ≫ Pi.π (pulled p F) i =
      (Scheme.Modules.pullback p).map (Pi.π F i) := by
    exact (congrArg (· ≫ Pi.π (pulled p F) i)
      (PreservesProduct.iso_hom (Scheme.Modules.pullback p) F)).trans (piComparison_comp_π _ _ _)
  refine (component _ _ i).trans ?_
  exact (congrArg (fun f => f.app (p ⁻¹ᵁ W) (p.pullbackSections (∏ᶜ F) W z)) k).trans
    ((p.pullbackSections_naturality _ W (Pi.π F i) z).trans
      (congrArg (p.pullbackSections (F i) W) (component F z i).symm))

def pulledFrames (i : ι) : LineFrame (pulled p F i) (p ⁻¹ᵁ U) := (a i).onPreimage p

theorem pull_write (h : W ≤ U) (v : ι → Γ(X,W)) :
    (pullProduct p F).hom.app (p ⁻¹ᵁ W) (p.pullbackSections (∏ᶜ F) W (writeAt a h v)) =
      writeAt (pulledFrames p a) (p.preimage_mono h) (p.app W ∘ v) := by
  apply (components (pulled p F) (p ⁻¹ᵁ W)).injective
  funext i
  refine (pull_component p (writeAt a h v) i).trans ?_
  refine Eq.trans ?_ (writeAt_comp (pulledFrames p a) (p.preimage_mono h) (p.app W ∘ v) i).symm
  exact (congrArg (p.pullbackSections (F i) W) (writeAt_comp a h v i)).trans
    (((p.pullbackSections (F i) W).map_smulₛₗ _ _).trans
      (congrArg ((p.app W (v i)) • ·)
        (p.pullbackSections_restrict (F i) U (homOfLE h) (a i).section₀).symm))
end

section
/-! I, §7.5. The pulled transition in the pulled columns agrees on every original section. -/
open EPI.Incidence.Coble.TwoWeights (map_shift shift)
open AffineParameters
open CategoryTheory.Limits
variable {d : ℕ} {F : Fin (d+1) → X.Modules} (a : ∀ i, LineFrame (F i) U)
variable {Y : Scheme.{u}} (p : Y ⟶ X)

theorem res_pull (h : W ≤ U) (c : Γ(X,U)) :
    p.app W (res h c) = res (p.preimage_mono h) (p.app U c) :=
  ConcreteCategory.congr_hom (p.naturality (homOfLE h).op) c

theorem powerChange_pull (c : Γ(X,U ⊓ O)) (k : W ≤ U ⊓ O) (z : Γ(∏ᶜ F,W)) :
    (pullProduct p F).hom.app (p ⁻¹ᵁ W) (p.pullbackSections (∏ᶜ F) W
      ((powerChange a c).app k z)) =
    (powerChange (O:=p ⁻¹ᵁ O) (pulledFrames p a) (p.app (U ⊓ O) c)).app (p.preimage_mono k)
      ((pullProduct p F).hom.app (p ⁻¹ᵁ W) (p.pullbackSections (∏ᶜ F) W z)) := by
  let h := k.trans inf_le_left
  let l := k.trans inf_le_right
  obtain ⟨v,rfl⟩ := (writeAt a h).surjective z
  let Q := powerChange (O:=p ⁻¹ᵁ O) (pulledFrames p a) (p.app (U ⊓ O) c)
  let r := res k c
  refine (congrArg (fun x => (pullProduct p F).hom.app (p ⁻¹ᵁ W)
      (p.pullbackSections (∏ᶜ F) W x)) (powerChange_apply a c h l v)).trans ?_
  refine (pull_write p a h (AffineParameters.shear r d v)).trans ?_
  refine Eq.trans ?_ (congrArg (Q.app (p.preimage_mono k)) (pull_write p a h v)).symm
  refine Eq.trans ?_ (powerChange_apply (O:=p ⁻¹ᵁ O) (pulledFrames p a) (p.app (U ⊓ O) c)
    (p.preimage_mono h) (p.preimage_mono l) (p.app W ∘ v)).symm
  exact congrArg (writeAt (pulledFrames p a) (p.preimage_mono h))
    ((slide_res (p.app W).hom r v).trans
      (congrArg (fun s => slide s d (p.app W ∘ v)) (res_pull p k c)))
end

section
/-! I, §7.5. Pull both charts of the family, including their prescribed comparison. -/
open EPI.Incidence.Coble.TwoWeights (map_shift shift)
open AffineParameters
open CategoryTheory.Limits
variable {d : ℕ} {F : Fin (d+1) → X.Modules} (a : ∀ i, LineFrame (F i) U)
variable {Y : Scheme.{u}} (p : Y ⟶ X)

/-- The corrected column presentation, retaining the specified
coordinate equivalence on both members of the cover. -/
structure PowerCharts (P : X.Modules) (a : ∀ i, LineFrame (F i) U) (c : Γ(X,U ⊓ O)) where
  near : IsoOn P (∏ᶜ F) U
  far : IsoOn P (∏ᶜ F) O
  change : ∀ (W : X.Opens) (h : W ≤ U) (l : W ≤ O) (z : Γ(P,W)),
    near.app h z = (powerChange a c).app (le_inf h l) (far.app l z)

def columnCharts (c : Γ(X,U ⊓ O)) : PowerCharts (byColumns a c) a c :=
  ⟨firstOn _,secondOn _,fun _ => transition _⟩

def pullMany {ι : Type} [Fintype ι] {G : ι → X.Modules} (e : IsoOn P (∏ᶜ G) U) :
    IsoOn ((Scheme.Modules.pullback p).obj P) (∏ᶜ (pulled p G)) (p ⁻¹ᵁ U) :=
  (e.pull p).trans (IsoOn.ofIso (pullProduct p G) _)

theorem pullMany_apply {ι : Type} [Fintype ι] {G : ι → X.Modules}
    (e : IsoOn P (∏ᶜ G) U) (h : W ≤ U) (z : Γ(P,W)) :
    (pullMany p e).app (p.preimage_mono h) (p.pullbackSections P W z) =
      (pullProduct p G).hom.app (p ⁻¹ᵁ W) (p.pullbackSections (∏ᶜ G) W (e.app h z)) :=
  congrArg ((pullProduct p G).hom.app (p ⁻¹ᵁ W)) (e.pull_apply p h z)

variable {a} {c : Γ(X,U ⊓ O)}

def PowerCharts.pull (A : PowerCharts P a c) :
    PowerCharts (O:=p ⁻¹ᵁ O) ((Scheme.Modules.pullback p).obj P) (pulledFrames p a)
      (p.app (U ⊓ O) c) where
  near := pullMany p A.near
  far := pullMany p A.far
  change T h l z := by
    let i := (pullMany p A.near).toMap.narrow (p.preimage_mono (inf_le_left : U ⊓ O ≤ U))
    let j := (pullMany p A.far).toMap.narrow (p.preimage_mono (inf_le_right : U ⊓ O ≤ O))
    let q := powerChange (O:=p ⁻¹ᵁ O) (pulledFrames p a) (p.app (U ⊓ O) c)
    refine MapOn.pull_ext p (U:=U ⊓ O) i (q.toMap.comp j) ?_ (le_inf h l) z
    intro W k x
    let b := k.trans inf_le_left
    let v := k.trans inf_le_right
    exact (pullMany_apply p A.near b x).trans
      ((congrArg (fun w => (pullProduct p F).hom.app (p ⁻¹ᵁ W)
        (p.pullbackSections (∏ᶜ F) W w)) (A.change W b v x)).trans
        ((powerChange_pull a p c k _).trans
          (congrArg (q.app (p.preimage_mono k)) (pullMany_apply p A.far v x).symm)))
end

end
end EPI.FastChain.Overlap
