import EPIPaperICommonOverlapSimultaneousTrivialization

/-! I, §7.5. Explicit generators for the internal Hom, dual and coarse product. Product rescaling by evaluation. -/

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
/-! I, §7.5. Read internal Hom sections as local morphisms, with actual evaluation. -/
open EPI.FastChain.Coarse

def MapOn.ofOver (t : M.over U ⟶ N.over U) : MapOn M N U where
  app h := (t.val.app (op (Over.mk (homOfLE h)))).hom
  natural h j z :=
    PresheafOfModules.naturality_apply t.val
      (Over.homMk j (by exact Subsingleton.elim _ _) :
        Over.mk (homOfLE (j.le.trans h)) ⟶ Over.mk (homOfLE h)).op z

theorem MapOn.toOver_ofOver (t : M.over U ⟶ N.over U) :
    (MapOn.ofOver t).toOver = t := by
  ext W z
  rfl

def homSection (f : MapOn M N U) : Γ(homSheaf M N,U) :=
  (SheafOfModules.ihomObjEquiv (R:=X.sheaf) M N U).symm f.toOver

def sectionHom (z : Γ(homSheaf M N,U)) : MapOn M N U :=
  .ofOver (SheafOfModules.ihomObjEquiv (R:=X.sheaf) M N U z)

theorem sectionHom_val (z : Γ(homSheaf M N,U)) (h : W ≤ U) (x : Γ(M,W)) :
    (sectionHom z).app h x = localApply M N z (homOfLE h) x := rfl

theorem sectionHom_injective : Function.Injective (sectionHom (M:=M) (N:=N) (U:=U)) := by
  intro a b e
  apply (SheafOfModules.ihomObjEquiv (R:=X.sheaf) M N U).injective
  exact (MapOn.toOver_ofOver _).symm.trans
    ((congrArg MapOn.toOver e).trans (MapOn.toOver_ofOver _))

theorem sectionHom_section (f : MapOn M N U) : sectionHom (homSection f) = f := by
  unfold sectionHom homSection
  erw [Equiv.apply_symm_apply]
  rfl
end

section
/-! I, §7.5. Restrict and rescale internal Hom sections. Evaluation at the source frame determines the section. -/
open EPI.FastChain.Coarse
variable (m : LineFrame M U) (n : LineFrame N U)

theorem hom_shrink (z : Γ(homSheaf M N,U)) (i : W ⟶ U) (h : V ≤ W) (s : Γ(M,V)) :
    (sectionHom (M:=M) (N:=N) (U:=W) (shrink (homSheaf M N) i z)).app h s =
      (sectionHom z).app (h.trans i.le) s :=
  SheafOfModules.ihomObjEquiv_map_app (R:=X.sheaf) M N z i (homOfLE h) s

theorem hom_smul (r : Γ(X,U)) (z : Γ(homSheaf M N,U)) (h : W ≤ U) (s : Γ(M,W)) :
    (sectionHom (M:=M) (N:=N) (U:=U) (r • z)).app h s =
      res h r • (sectionHom z).app h s :=
  SheafOfModules.ihomObjEquiv_smul_app (R:=X.sheaf) M N U r z (homOfLE h) s

theorem hom_smul_self (r : Γ(X,U)) (z : Γ(homSheaf M N,U)) (s : Γ(M,U)) :
    (sectionHom (M:=M) (N:=N) (U:=U) (r • z)).app le_rfl s =
      r • (sectionHom z).app le_rfl s :=
  (hom_smul r z le_rfl s).trans (congrArg (· • (sectionHom z).app le_rfl s) (res_self r))

theorem hom_at_gen {a b : Γ(homSheaf M N,U)}
    (d : (sectionHom a).app le_rfl m.section₀ = (sectionHom b).app le_rfl m.section₀) :
    a = b :=
  sectionHom_injective (MapOn.ext fun _ => MapOn.frame_ext m _ _ d)

def matchFrames : Γ(homSheaf M N,U) := homSection (exchange m n).toMap

theorem match_gen (h : W ≤ U) :
    (sectionHom (matchFrames m n)).app h (gen m h) = gen n h := by
  rw [matchFrames,sectionHom_section]
  exact exchange_gen m n h
end

section
/-! I, §7.5. Trivialize the internal Hom by matching the chosen generators on all subopens. -/
open EPI.FastChain.Coarse
variable (m : LineFrame M U) (n : LineFrame N U)

theorem match_smaller (i : W ⟶ U) :
    (sectionHom (M:=M) (N:=N) (U:=W) (shrink (homSheaf M N) i (matchFrames m n))).app
      le_rfl (gen m i.le) = gen n i.le :=
  (hom_shrink (matchFrames m n) i le_rfl _).trans (match_gen m n _)

def homFrame : LineFrame (homSheaf M N) U where
  section₀ := matchFrames m n
  frame W i := by
    let a : Γ(homSheaf M N,W) := shrink (homSheaf M N) i (matchFrames m n)
    have k (r : Γ(X,W)) :
        (sectionHom (M:=M) (N:=N) (U:=W) (r • a)).app le_rfl (gen m i.le) =
          r • gen n i.le :=
      (hom_smul_self r a _).trans (congrArg (r • ·) (match_smaller m n i))
    constructor
    · intro r t d
      apply (n.frame W i).injective
      exact (k r).symm.trans ((congrArg (fun z : Γ(homSheaf M N,W) =>
        (sectionHom z).app le_rfl (gen m i.le)) d).trans (k t))
    intro z
    obtain ⟨r,d⟩ := (n.frame W i).surjective ((sectionHom z).app le_rfl (gen m i.le))
    exact ⟨r,hom_at_gen (m.restrict i) ((k r).trans d)⟩

theorem homFrame_eval :
    (sectionHom (homFrame m n).section₀).app le_rfl m.section₀ = n.section₀ :=
  (congrArg ((sectionHom (matchFrames m n)).app le_rfl) (gen_self m).symm).trans
    ((match_gen m n _).trans (gen_self n))

theorem homFrame_restrict (i : W ⟶ U) :
    (homFrame m n).restrict i = homFrame (m.restrict i) (n.restrict i) :=
  line_eq (hom_at_gen (m.restrict i)
    ((match_smaller m n i).trans (homFrame_eval (m.restrict i) (n.restrict i)).symm))
end

section
/-! I, §7.5. Frames of the dual and the coarse product, with their evaluation on every section. -/
open EPI.FastChain.Coarse
variable (m : LineFrame M U) (n : LineFrame N U)

def dualFrame : LineFrame (dualOf M) U := homFrame m (unitFrame U)

def prodFrame : LineFrame (product M N) U := homFrame (dualFrame m) n

theorem dualFrame_eval :
    (sectionHom (dualFrame m).section₀).app le_rfl m.section₀ = (1 : Γ(X,U)) :=
  homFrame_eval _ _

theorem dualFrame_restrict (i : W ⟶ U) :
    (dualFrame m).restrict i = dualFrame (m.restrict i) := by
  have k : (unitFrame U).restrict i = unitFrame W :=
    line_eq (map_one (X.presheaf.map i.op).hom)
  exact (homFrame_restrict m (unitFrame U) i).trans (congrArg (homFrame (m.restrict i)) k)

theorem prodFrame_restrict (i : W ⟶ U) :
    (prodFrame m n).restrict i = prodFrame (m.restrict i) (n.restrict i) :=
  (homFrame_restrict (dualFrame m) n i).trans
    (congrArg (fun z => homFrame z (n.restrict i)) (dualFrame_restrict m i))

theorem prodFrame_eval (x : Γ(dualOf M,U)) :
    (sectionHom (prodFrame m n).section₀).app le_rfl x =
      (show Γ(X,U) from (sectionHom x).app le_rfl m.section₀) • n.section₀ := by
  obtain ⟨r,rfl⟩ := (dualFrame m).at_self.surjective x
  have v : (sectionHom (M:=M) (N:=unit X) (U:=U)
      (r • (dualFrame m).section₀)).app le_rfl m.section₀ = r :=
    (hom_smul_self r (dualFrame m).section₀ _).trans
      ((congrArg (fun d : Γ(X,U) => r * d) (dualFrame_eval m)).trans (mul_one r))
  exact (((sectionHom (prodFrame m n).section₀).app le_rfl).map_smul r _).trans
    ((congrArg (r • ·) (homFrame_eval (dualFrame m) n)).trans
      (congrArg (fun a : Γ(X,U) => a • n.section₀) v.symm))
end

section
/-! I, §7.5. The two factors rescale the product frame by the literal product. -/
open EPI.FastChain.Coarse
variable (m : LineFrame M U) (n : LineFrame N U)

theorem prodFrame_scale {a b : Γ(X,U)} {m' : LineFrame M U} {n' : LineFrame N U}
    (l : m'.section₀ = a • m.section₀) (r : n'.section₀ = b • n.section₀) :
    (prodFrame m' n').section₀ = (a*b) • (prodFrame m n).section₀ := by
  let t := (dualFrame m).section₀
  have e : (sectionHom t).app le_rfl m'.section₀ = (show Γ(X,U) from a) :=
    (congrArg ((sectionHom t).app le_rfl) l).trans
      ((((sectionHom t).app le_rfl).map_smul _ _).trans
        ((congrArg (fun z : Γ(X,U) => a*z) (dualFrame_eval m)).trans (mul_one a)))
  apply hom_at_gen (dualFrame m)
  refine (prodFrame_eval m' n' t).trans ?_
  refine Eq.trans ?_ (hom_smul_self (a*b) (prodFrame m n).section₀ t).symm
  refine Eq.trans ?_ (congrArg ((a*b) • ·) (homFrame_eval (dualFrame m) n)).symm
  exact (congrArg (fun z : Γ(X,U) => z • n'.section₀) e).trans
    ((congrArg (a • ·) r).trans (mul_smul a b n.section₀).symm)
end

end
end EPI.FastChain.Overlap
