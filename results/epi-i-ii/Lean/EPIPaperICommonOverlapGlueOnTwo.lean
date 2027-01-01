import EPIPaperICommonOverlapMapsOnOpens

/-! I, §7.5. Glue the actual restrictions by a transition. Preserve coordinates and finite presentation. -/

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
/-! I, §7.5. The direct image of a restriction and its module structure. -/
/-- The direct image of an arbitrary restriction. In particular the
sheaf can have nontrivial character modules at the two nodes. -/
abbrev part (M : X.Modules) (U : X.Opens) :=
  (pushforward U.ι).obj (M.restrict U.ι)

theorem part_smul (r : Γ(X,W)) (s : Γ(M,slot U W)) :
    (r • (show (sectionsFunctor W).obj (part M U) from s) : (sectionsFunctor W).obj (part M U)) =
      (show (sectionsFunctor W).obj (part M U) from res (in_base U W) r • s) := by
  change (U.ι.appIso _).inv (U.ι.app W r) • s = (res (in_base U W) r • s : Γ(M,slot U W))
  exact congrArg (· • s) (ConcreteCategory.congr_hom (U.ι.app_appIso_inv W) r)

def partLinear (h : O ≤ U) (f : MapOn M N O) (W : X.Opens) :
    (sectionsFunctor W).obj (part M U) →ₗ[Γ(X,W)] (sectionsFunctor W).obj (part N O) where
  toFun s := f.app (in_open O W) (shrink M (homOfLE (slot_mono h (le_refl W))) s)
  map_add' s t := (congrArg (f.app (in_open O W))
    ((shrink M (homOfLE (slot_mono h (le_refl W)))).map_add s t)).trans (map_add _ _ _)
  map_smul' r s := by
    let i : slot O W ⟶ slot U W := homOfLE (slot_mono h (le_refl W))
    let z := f.app (in_open O W) (shrink M i s)
    refine Eq.trans ?_ (part_smul (U:=O) (M:=N) r z).symm
    refine (congrArg (fun v : Γ(M,slot U W) => f.app (in_open O W) (shrink M i v))
      (part_smul (U:=U) (M:=M) r s)).trans ?_
    exact (congrArg (f.app (in_open O W)) ((shrink M i).map_smulₛₗ (res (in_base U W) r) s)).trans
      (((f.app (in_open O W)).map_smul _ _).trans (congrArg (· • f.app (in_open O W) (shrink M i s))
        (trans (in_base U W) i.le r)))
end

section
/-! I, §7.5. Restriction to an intersection followed by a transition isomorphism. -/
def cut (h : O ≤ U) (f : MapOn M N O) : part M U ⟶ part N O where
  val :=
    { app := fun W => asHom (A:=(sectionsFunctor W.unop).obj (part M U))
        (B:=(sectionsFunctor W.unop).obj (part N O)) (partLinear h f W.unop)
      naturality := by
        intro W V j
        ext t
        let k := homOfLE (slot_mono (le_refl O) j.unop.le)
        let i := homOfLE (slot_mono h (le_refl W.unop))
        let v := homOfLE (slot_mono h j.unop.le)
        let l := homOfLE (slot_mono h (le_refl V.unop))
        let w := homOfLE (slot_mono (le_refl U) j.unop.le)
        exact (congrArg (f.app (in_open O V.unop)) (nested M t w l v)).trans
          ((congrArg (f.app (in_open O V.unop)) (nested M t i k v).symm).trans
            (f.natural (in_open O W.unop) k _)) }

theorem cut_apply (h : O ≤ U) (f : MapOn M N O) (s : Γ(M,slot U W)) :
    (cut h f).app W s = (show Γ(N,slot O W) from f.app (in_open O W)
      (shrink M (homOfLE (slot_mono h (le_refl W))) s)) := rfl

theorem restrict_bijective (M : X.Modules) (i : V ⟶ W) (e : V = W) :
    Function.Bijective (shrink M i) := by
  subst V
  change Function.Bijective (M.presheaf.map i.op)
  rw [Subsingleton.elim i (𝟙 _),op_id,M.presheaf.map_id]
  exact Function.bijective_id

theorem cut_bijective (h : O ≤ U) (f : IsoOn M N O) (e : slot O W = slot U W) :
    Function.Bijective ((sectionsFunctor W).map (cut h f.toMap)) :=
  (f.app (in_open O W)).bijective.comp (restrict_bijective M (homOfLE (slot_mono h (le_refl W))) e)
end

section
/-! I, §7.5. Gluing along two arbitrary opens. The projections identify all local sections. -/
open CategoryTheory.Limits
variable (e : IsoOn N M (U ⊓ O))

/-- Glue the two actual restrictions. The transition takes the
coordinates on O to the coordinates on U. -/
abbrev glued :=
  Limits.pullback (cut (inf_le_left : U ⊓ O ≤ U) (IsoOn.refl M _).toMap)
    (cut (inf_le_right : U ⊓ O ≤ O) e.toMap)

abbrev first : glued e ⟶ part M U := pullback.fst _ _
abbrev second : glued e ⟶ part N O := pullback.snd _ _

theorem glue_square : IsPullback (first e) (second e)
    (cut (inf_le_left : U ⊓ O ≤ U) (IsoOn.refl M _).toMap)
    (cut (inf_le_right : U ⊓ O ≤ O) e.toMap) := IsPullback.of_hasPullback _ _

theorem first_iso (h : W ≤ U) : IsIso ((sectionsFunctor W).map (first e)) := by
  refine ((glue_square e).map (sectionsFunctor W)).isIso_fst_of_isIso ?_
  apply module_iso
  apply cut_bijective
  rw [slot_eq,slot_eq,inf_assoc,inf_eq_right.mpr (inf_le_right.trans h)]

theorem second_iso (h : W ≤ O) : IsIso ((sectionsFunctor W).map (second e)) := by
  refine ((glue_square e).map (sectionsFunctor W)).isIso_snd_of_isIso ?_
  apply module_iso
  apply cut_bijective
  rw [slot_eq,slot_eq,inf_assoc,inf_eq_right.mpr h]
end

section
/-! I, §7.5. Read each projection back in the original sheaf over every smaller open. -/
theorem below (h : W ≤ U) : W ≤ slot U W := by rw [slot_eq]; exact le_inf h le_rfl

theorem through (h : W ≤ U) (z : Γ(M,W)) :
    shrink M (homOfLE (below h)) (shrink M (homOfLE (in_base U W)) z) = z := by
  exact (nested M z (homOfLE (in_base U W)) (homOfLE (below h)) (𝟙 W)).trans (by rw [op_id,M.presheaf.map_id];rfl)

theorem through_res (h : W ≤ U) (r : Γ(X,W)) :
    res (below h) (res (in_base U W) r) = r :=
  (trans (in_base U W) (below h) r).trans (res_self r)

def readPart (p : M ⟶ part N U) : MapOn M N U where
  app {W} h :=
    { toFun := fun z => shrink N (homOfLE (below h)) (p.app W z)
      map_add' := by
        intro a b
        exact (congrArg (shrink N (homOfLE (below h))) (map_add ((sectionsFunctor W).map p).hom a b)).trans
          (map_add _ _ _)
      map_smul' := by
        intro r z
        have a := (((sectionsFunctor W).map p).hom.map_smul r z).trans (part_smul (U:=U) (M:=N) r (p.app W z))
        let i := homOfLE (below h)
        exact (congrArg (shrink N i) a).trans (((shrink N i).map_smulₛₗ _ _).trans
          (congrArg (· • shrink N i (p.app W z)) (through_res h r))) }
  natural {V W} h j t := by
    let i := homOfLE (below (j.le.trans h))
    let l := homOfLE (slot_mono (le_refl U) j.le)
    let k := homOfLE (j.le.trans (below h))
    have a := Hom.naturality_apply p j t
    exact (congrArg (shrink N i) a).trans ((nested N (show Γ(N,slot U W) from p.app W t) l i k).trans
      (nested N (show Γ(N,slot U W) from p.app W t) (homOfLE (below h)) j k).symm)
end

section
/-! I, §7.5. Both local charts and their transition on smaller intersections. -/
def openIso (p : M ⟶ part N U) (t : ∀ W ≤ U, IsIso ((sectionsFunctor W).map p)) :
    IsoOn M N U :=
  IsoOn.ofMap (readPart p) fun W h =>
    have := t W h
    (restrict_bijective N (homOfLE (below h)) (le_antisymm (below h) (in_base _ _))).comp
      (ConcreteCategory.bijective_of_isIso ((sectionsFunctor W).map p))

variable (e : IsoOn N M (U ⊓ O))

def firstOn : IsoOn (glued e) M U :=
  openIso (first e) (fun _ => first_iso e)

def secondOn : IsoOn (glued e) N O :=
  openIso (second e) (fun _ => second_iso e)

theorem transition (h : W ≤ U) (v : W ≤ O) (z : Γ(glued e,W)) :
    (firstOn e).app h z = e.app (le_inf h v) ((secondOn e).app v z) := by
  have k := ConcreteCategory.congr_hom ((sectionsFunctor W).congr_map (glue_square e).w) z
  rw [Functor.map_comp,Functor.map_comp] at k
  let i := homOfLE (below (le_inf h v))
  let j := homOfLE (slot_mono (inf_le_left : U ⊓ O ≤ U) (le_refl W))
  let l := homOfLE (slot_mono (inf_le_right : U ⊓ O ≤ O) (le_refl W))
  exact (nested M (show Γ(M,slot U W) from (first e).app W z) j i (homOfLE (below h))).symm.trans
    ((congrArg (shrink M i) k).trans
      ((e.natural (in_open _ W) i (shrink N l ((second e).app W z))).symm.trans
        (congrArg (e.app (le_inf h v)) (nested N (show Γ(N,slot O W) from (second e).app W z) l i (homOfLE (below v))))))
end

section
/-! I, §7.5. Finite presentation from the two halves of the cover. -/
def sourceIso (p : M ⟶ part N U) (t : ∀ W ≤ U, IsIso ((sectionsFunctor W).map p)) :
    M.restrict U.ι ≅ N.restrict U.ι := by
  have := iso_restrict p t
  exact asIso ((restrictFunctor U.ι).map p) ≪≫
    (restrictFunctorAdjCounitIso U.ι).app (N.restrict U.ι)

theorem glued_finite [M.IsFinitePresentation] [N.IsFinitePresentation] (c : U ⊔ O = ⊤)
    (e : IsoOn N M (U ⊓ O)) : (glued e).IsFinitePresentation := by
  let D : Bool → X.Opens := fun b => if b then O else U
  have v : ⨆ b, D b = ⊤ := by simpa [D,iSup_bool_eq,sup_comm] using c
  apply isFinitePresentation_of_isFinitePresentation_restrict _ D v
  rintro (_ | _)
  · exact (SheafOfModules.isFinitePresentation U.toScheme.ringCatSheaf).prop_of_iso
      (sourceIso (first e) (fun _ => first_iso e)).symm (isFinitePresentation_restrict U.ι M)
  exact (SheafOfModules.isFinitePresentation O.toScheme.ringCatSheaf).prop_of_iso
    (sourceIso (second e) (fun _ => second_iso e)).symm (isFinitePresentation_restrict O.ι N)
end

end
end EPI.FastChain.Overlap
