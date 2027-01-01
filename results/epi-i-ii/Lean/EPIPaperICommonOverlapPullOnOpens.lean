import EPIPaperICommonOverlapPrescribedExtension
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! I, §7.5. Pull local splittings along an arbitrary morphism. Detect maps on sections from downstairs, including for nonflat base changes. -/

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
/-! I, §7.5. Encoding a local map by a map into the direct image and reading it back. -/
def MapOn.extend (f : MapOn M N U) : M ⟶ part N U where
  val :=
    { app := fun W =>
        let j := homOfLE (in_base U W.unop)
        asHom (A:=(sectionsFunctor W.unop).obj M) (B:=(sectionsFunctor W.unop).obj (part N U))
          { toFun := fun s => f.app (in_open U W.unop) (shrink M j s)
            map_add' a b := (congrArg (f.app (in_open U W.unop))
              ((shrink M j).map_add a b)).trans (map_add _ _ _)
            map_smul' r s := (congrArg (f.app (in_open U W.unop))
              ((shrink M j).map_smulₛₗ r s)).trans (((f.app (in_open U W.unop)).map_smul _ _).trans
                (part_smul (M:=N) (U:=U) r _).symm) }
      naturality := by
        intro W V k
        ext s
        let j := homOfLE (in_base U V.unop)
        let i := homOfLE (in_base U W.unop)
        let l := homOfLE (slot_mono (le_refl U) k.unop.le)
        let m := homOfLE (j.le.trans k.unop.le)
        exact (congrArg (f.app (in_open U V.unop))
          ((nested M s k.unop j m).trans (nested M s i l m).symm)).trans
          (f.natural (in_open U W.unop) l _) }

theorem MapOn.extend_apply (f : MapOn M N U) (z : Γ(M,W)) :
    f.extend.app W z = (show Γ(N,slot U W) from
      f.app (in_open U W) (shrink M (homOfLE (in_base U W)) z)) := rfl

theorem MapOn.read_extend (f : MapOn M N U) (h : W ≤ U) (z : Γ(M,W)) :
    (readPart f.extend).app h z = f.app h z :=
  (f.natural (in_open U W) (homOfLE (below h))
    (shrink M (homOfLE (in_base U W)) z)).symm.trans (congrArg (f.app h) (through h z))
end

section
/-! I, §7.5. A local map out of a pullback is determined by sections on the original open. -/
variable {Y : Scheme.{u}} (p : Y ⟶ X) {B : Y.Modules}

theorem pre_slot (U W : X.Opens) :
    slot (p ⁻¹ᵁ U) (p ⁻¹ᵁ W) = p ⁻¹ᵁ (slot U W) := by
  rw [slot_eq,slot_eq]
  rfl

theorem MapOn.pull_ext (f g : MapOn ((pullback p).obj M) B (p ⁻¹ᵁ U))
    (a : ∀ (W : X.Opens) (h : W ≤ U) (s : Γ(M,W)),
      f.app (p.preimage_mono h) (p.pullbackSections M W s) =
        g.app (p.preimage_mono h) (p.pullbackSections M W s))
    {T : Y.Opens} (h : T ≤ p ⁻¹ᵁ U) (z : Γ((pullback p).obj M,T)) :
    f.app h z = g.app h z := by
  have eq : f.extend = g.extend := by
    apply pullback_hom_ext
    intro W s
    let i := homOfLE (in_base U W)
    let j := homOfLE (pre_slot p U W).le
    let k := homOfLE (p.preimage_mono i.le)
    let l := homOfLE (in_base (p ⁻¹ᵁ U) (p ⁻¹ᵁ W))
    let q := p.pullbackSections M W s
    have m : shrink ((pullback p).obj M) j (p.pullbackSections M (slot U W) (shrink M i s)) =
        shrink ((pullback p).obj M) l q :=
      (congrArg (shrink ((pullback p).obj M) j) (p.pullbackSections_restrict M W i s).symm).trans
        (nested ((pullback p).obj M) q k j l)
    have b := a (slot U W) (in_open _ _) (shrink M i s)
    refine (congrArg (f.app (in_open _ _)) m.symm).trans ?_
    exact (f.natural (p.preimage_mono (in_open U W)) j _).trans
      ((congrArg (shrink B j) b).trans
        ((g.natural (p.preimage_mono (in_open U W)) j _).symm.trans
          (congrArg (g.app (in_open _ _)) m)))
  exact (f.read_extend h z).symm.trans
    ((congrArg (fun l => (readPart l).app h z) eq).trans (g.read_extend h z))
end

section
/-! I, §7.5. Pull sections directly on each intersection with the chosen open. -/
variable {Y : Scheme.{u}} (p : Y ⟶ X) {B : Y.Modules}

abbrev joined (p : Y ⟶ X) (U W : X.Opens) := slot (p ⁻¹ᵁ U) (p ⁻¹ᵁ W)

theorem part_pull_scalar (U : X.Opens) (r : Γ(X,W)) :
    p.appLE (slot U W) (joined p U W) (pre_slot p U W).le (res (in_base U W) r) =
      res (in_base (p ⁻¹ᵁ U) (p ⁻¹ᵁ W)) (p.app W r) :=
  ConcreteCategory.congr_hom (p.map_appLE (pre_slot p U W).le (homOfLE (in_base U W)).op) r

def partPullLinear (N : X.Modules) (U W : X.Opens) :
    (sectionsFunctor W).obj (part N U) →ₗ[Γ(X,W)]
      (sectionsFunctor W).obj ((pushforward p).obj (part ((pullback p).obj N) (p ⁻¹ᵁ U))) where
  toFun s := p.pullbackSectionsLE N (slot U W) (joined p U W) (pre_slot p U W).le s
  map_add' x y := map_add (p.pullbackSectionsLE N _ _ (pre_slot p U W).le) x y
  map_smul' r s := by
    let a := p.pullbackSectionsLE N (slot U W) (joined p U W) (pre_slot p U W).le
    refine (congrArg a (part_smul (M:=N) (U:=U) r s)).trans ?_
    exact (a.map_smulₛₗ _ _).trans ((congrArg (· • a s) (part_pull_scalar p U r)).trans
      (part_smul (M:=(pullback p).obj N) (U:=p ⁻¹ᵁ U) (p.app W r) (a s)).symm)
end

section
/-! I, §7.5. Pullback of local maps by adjunction on the whole scheme. -/
variable {Y : Scheme.{u}} (p : Y ⟶ X) {B : Y.Modules}

def partPull (N : X.Modules) (U : X.Opens) :
    part N U ⟶ (pushforward p).obj (part ((pullback p).obj N) (p ⁻¹ᵁ U)) where
  val :=
    { app := fun W => asHom (A:=(sectionsFunctor W.unop).obj (part N U))
        (B:=(sectionsFunctor W.unop).obj
          ((pushforward p).obj (part ((pullback p).obj N) (p ⁻¹ᵁ U)))) (partPullLinear p N U W.unop)
      naturality := by
        intro W V j
        ext z
        let k := homOfLE (slot_mono (le_refl U) j.unop.le)
        let l := homOfLE (slot_mono (le_refl (p ⁻¹ᵁ U)) (p.preimage_mono j.unop.le))
        exact (p.pullbackSectionsLE_map N (slot U W.unop) (joined p U V.unop)
          (l.le.trans (pre_slot p U W.unop).le) k (pre_slot p U V.unop).le z).trans
          (p.presheaf_map_pullbackSectionsLE N _ _ (pre_slot p U W.unop).le l z).symm }

def MapOn.pull (f : MapOn M N U) :
    MapOn ((pullback p).obj M) ((pullback p).obj N) (p ⁻¹ᵁ U) :=
  readPart (((pullbackPushforwardAdjunction p).homEquiv _ _).symm (f.extend ≫ partPull p N U))
end

section
/-! I, §7.5. Naturality for original sections, including all smaller opens upstairs. -/
variable {Y : Scheme.{u}} (p : Y ⟶ X) {B : Y.Modules}

theorem MapOn.pull_apply (f : MapOn M N U) (h : W ≤ U) (z : Γ(M,W)) :
    (f.pull p).app (p.preimage_mono h) (p.pullbackSections M W z) =
      p.pullbackSections N W (f.app h z) := by
  let D := part ((pullback p).obj N) (p ⁻¹ᵁ U)
  let ψ := f.extend ≫ partPull p N U
  let e := (pullbackPushforwardAdjunction p).homEquiv M D
  let k := homOfLE (below (p.preimage_mono h))
  have r := (pullbackPushforwardAdjunction_homEquiv_app_apply p (e.symm ψ) W z).symm.trans
    (congrArg (fun w => w.app W z) (e.apply_symm_apply ψ))
  refine (congrArg (shrink ((pullback p).obj N) k) r).trans ?_
  let a : Γ(N,slot U W) := f.extend.app W z
  let t := k.le.trans (pre_slot p U W).le
  refine (p.presheaf_map_pullbackSectionsLE N _ _ (pre_slot p U W).le k a).trans ?_
  refine (p.pullbackSectionsLE_map N _ _ t (homOfLE (below h)) le_rfl a).symm.trans ?_
  exact (p.pullbackSectionsLE_self N W _).trans
    (congrArg (p.pullbackSections N W) (f.read_extend h z))

theorem MapOn.pull_apply_le (f : MapOn M N U) (h : W ≤ U) {T : Y.Opens}
    (v : T ≤ p ⁻¹ᵁ W) (z : Γ(M,W)) :
    (f.pull p).app (v.trans (p.preimage_mono h)) (p.pullbackSectionsLE M W T v z) =
      p.pullbackSectionsLE N W T v (f.app h z) :=
  ((f.pull p).natural (p.preimage_mono h) (homOfLE v) _).trans
    (congrArg (shrink ((pullback p).obj N) (homOfLE v)) (f.pull_apply p h z))
end

section
/-! I, §7.5. Transport a local identification to every base change. -/
variable {Y : Scheme.{u}} (p : Y ⟶ X) {B : Y.Modules}
variable {T : Y.Opens}

theorem IsoOn.pull_left (e : IsoOn M N U) (h : T ≤ p ⁻¹ᵁ U)
    (z : Γ((pullback p).obj M,T)) :
    (e.symm.toMap.pull p).app h ((e.toMap.pull p).app h z) = z := by
  refine MapOn.pull_ext p ((e.symm.toMap.pull p).comp (e.toMap.pull p))
    (IsoOn.refl _ _).toMap ?_ h z
  intro W v x
  exact (congrArg ((e.symm.toMap.pull p).app (p.preimage_mono v))
    (e.toMap.pull_apply p v x)).trans ((e.symm.toMap.pull_apply p v _).trans
      (congrArg (p.pullbackSections M W) ((e.app v).symm_apply_apply x)))

def IsoOn.pull (e : IsoOn M N U) :
    IsoOn ((pullback p).obj M) ((pullback p).obj N) (p ⁻¹ᵁ U) :=
  IsoOn.ofMap (e.toMap.pull p) (fun _ h =>
    ⟨Function.LeftInverse.injective (fun z => e.pull_left p h z),
      Function.RightInverse.surjective (fun z => e.symm.pull_left p h z)⟩)

theorem IsoOn.pull_apply (e : IsoOn M N U) (h : W ≤ U) (z : Γ(M,W)) :
    (e.pull p).app (p.preimage_mono h) (p.pullbackSections M W z) =
      p.pullbackSections N W (e.app h z) :=
  e.toMap.pull_apply p h z

theorem IsoOn.pull_apply_le (e : IsoOn M N U) (h : W ≤ U) (v : T ≤ p ⁻¹ᵁ W) (z : Γ(M,W)) :
    (e.pull p).app (v.trans (p.preimage_mono h)) (p.pullbackSectionsLE M W T v z) =
      p.pullbackSectionsLE N W T v (e.app h z) :=
  e.toMap.pull_apply_le p h v z
end

end
end EPI.FastChain.Overlap
