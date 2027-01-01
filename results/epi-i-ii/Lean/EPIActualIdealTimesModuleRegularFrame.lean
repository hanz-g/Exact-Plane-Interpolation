import EPIActualIdealTimesModuleSingleGenerator
import EPIActualOpenModuleCompatibleBasis
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Regular principal coefficients times a native rank-one module
remain native rank one after the actual product sheafification.
The basis section and its ambient value use the same inclusion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.SchemeActualIdealTimesModule EPI.ActualIdealRegularFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry

namespace EPI.ActualIdealTimesRegularFrame
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules)
  (U : X.affineOpens) (a : Γ(X,U.val))
  (ha : IsSMulRegular Γ(X,U.val) a) (hI : I.ideal U = Ideal.span (Set.singleton a))

private abbrev P : X.Modules := (idealTimesModule I M).toSheafOfModules
private abbrev productInclusion : P I M ⟶ M := inclusion I M

private theorem ideal_scalar_read (V : X.Opens) (hV : V ≤ U.val) (r : Γ(X,V)) :
    (I.sheafι.app V) (scalarMulFrame I U a hI V hV r) =
      r * (X.presheaf.map (homOfLE hV).op a) := by
  let t := generatorSection I U a hI
  let z := I.sheaf.presheaf.map (homOfLE hV).op t
  let readCoeff (w : Γ(I.sheaf,V)) : Γ(X,V) :=
    Scheme.Modules.Hom.app (X := X) I.sheafι V w
  have h₁ : readCoeff (r • z) = r * readCoeff z :=
    Scheme.Modules.Hom.app_smul I.sheafι r z
  have ht : I.sheafι.app U.val t = a := by
    unfold t generatorSection
    exact I.sheafι_app_sectionMk _ _
  have h₂ : readCoeff z = X.presheaf.map (homOfLE hV).op a :=
    (I.sheafι_app_map (homOfLE hV) t).trans
      (congrArg (X.presheaf.map (homOfLE hV).op).hom ht)
  exact h₁.trans (congrArg (fun c : Γ(X,V) => r*c) h₂)

include ha hI in
private theorem ideal_restricted_generator (V : X.Opens) (hV : V ≤ U.val) :
    let c := X.presheaf.map (homOfLE hV).op a
    c ∈ I.sections V ∧
      Function.Injective (fun r : Γ(X,V) => r*c) ∧
      ∀ b ∈ I.sections V, ∃ r : Γ(X,V), r*c = b := by
  let c := X.presheaf.map (homOfLE hV).op a
  have h := scalar_mul_generator_bijective_on_subopen I U a hI ha V hV
  refine ⟨?_,?_,?_⟩
  · have hOne : I.sheafι.app V (scalarMulFrame I U a hI V hV 1) = c :=
      (ideal_scalar_read I U a hI V hV 1).trans (one_mul c)
    exact (congrArg (fun z : Γ(X,V) => z ∈ I.sections V) hOne).mp
      (I.sheafι_app_mem V (scalarMulFrame I U a hI V hV 1))
  · intro r r' he
    apply h.1
    apply I.sheafι_app_injective V
    exact (ideal_scalar_read I U a hI V hV r).trans
      (he.trans (ideal_scalar_read I U a hI V hV r').symm)
  · intro b hb
    obtain ⟨r,hr⟩ := h.2 (I.sectionMk b hb)
    exact ⟨r,(ideal_scalar_read I U a hI V hV r).symm.trans
      ((congrArg (I.sheafι.app V).hom hr).trans (I.sheafι_app_sectionMk b hb))⟩

private abbrev read (s : Γ(M,U.val)) (V : X.Opens) (hV : V ≤ U.val) (r : Γ(X,V)) :
    Γ(M,V) :=
  r • ((X.presheaf.map (homOfLE hV).op a) • M.presheaf.map (homOfLE hV).op s)

private theorem read_restrict (s : Γ(M,U.val)) {W V : X.Opens} (j : W ⟶ V)
    (hV : V ≤ U.val) (r : Γ(X,V)) :
    M.presheaf.map j.op (read M U a s V hV r) =
      read M U a s W (j.le.trans hV) (X.presheaf.map j.op r) := by
  have hcomp : j ≫ homOfLE hV = homOfLE (j.le.trans hV) := Subsingleton.elim _ _
  unfold read
  rw [M.map_smul j, M.map_smul j]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hcomp]

include ha hI in
private theorem read_injective (s : Γ(M,U.val))
    (hM : ∀ (V : X.Opens) (hV : V ≤ U.val), Function.Bijective
      (fun r : Γ(X,V) => r • M.presheaf.map (homOfLE hV).op s))
    (V : X.Opens) (hV : V ≤ U.val) :
    Function.Injective (read M U a s V hV) := by
  have hInj := (ideal_restricted_generator I U a ha hI V hV).2.1
  intro r t h
  apply hInj
  apply (hM V hV).1
  exact (mul_smul _ _ _).trans (h.trans (mul_smul _ _ _).symm)

include ha hI in
/-- The chosen ambient product generator already forms an actual
section basis on each subopen, including nonaffine opens. -/
theorem actualProduct_multiple_on_subopen (s : Γ(M,U.val))
    (hM : ∀ (V : X.Opens) (hV : V ≤ U.val), Function.Bijective
      (fun r : Γ(X,V) => r • M.presheaf.map (homOfLE hV).op s))
    (V : X.Opens) (hV : V ≤ U.val) (w : Γ(P I M,V)) :
    ∃ r : Γ(X,V), read M U a s V hV r = (productInclusion I M).app V w := by
  classical
  let N := sectionProductPresheaf I M
  let z : Γ(M,V) := w.val
  have hz : z ∈ N.sheafify.toSubmodule.obj (op V) := w.property
  obtain ⟨S,hS,hLoc⟩ := N.mem_sheafify_iff.mp hz
  have hChoice (x : V) : ∃ (W : X.Opens) (j : W ⟶ V), S j ∧ x.val ∈ W :=
    hS x.val x.property
  choose W j hj hx using hChoice
  have hCov : V ≤ ⨆ x : V, W x := fun x hx' =>
    Opens.mem_iSup.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩
  have hLocal (x : V) :
      ∃ r : Γ(X,W x), read M U a s (W x) ((j x).le.trans hV) r =
        M.presheaf.map (j x).op z := by
    let hW := (j x).le.trans hV
    let c := X.presheaf.map (homOfLE hW).op a
    let b := M.presheaf.map (homOfLE hW).op s
    obtain ⟨hc,_,hgen⟩ := ideal_restricted_generator I U a ha hI (W x) hW
    have hm : M.presheaf.map (j x).op z ∈ N.obj (op (W x)) := hLoc (j x) (hj x)
    change _ ∈ (sectionProductPresheaf I M).obj (op (W x)) at hm
    rw [raw_sectionProduct_eq_single_generator_range I M (W x) c b hc hgen (hM (W x) hW).2]
      at hm
    exact hm
  choose r hr using hLocal
  obtain ⟨t,ht,_⟩ : ∃! t : Γ(X,V), ∀ x : V, X.presheaf.map (j x).op t = r x :=
    X.sheaf.existsUnique_gluing' W V j hCov r fun x y => by
      let H := W x ⊓ W y
      let l : H ⟶ W x := homOfLE inf_le_left
      let k : H ⟶ W y := homOfLE inf_le_right
      let hH : H ≤ U.val := l.le.trans ((j x).le.trans hV)
      change X.presheaf.map l.op (r x) = X.presheaf.map k.op (r y)
      apply read_injective I M U a ha hI s hM H hH
      have hℓ := (read_restrict M U a s l ((j x).le.trans hV) (r x)).symm.trans
        (congrArg (M.presheaf.map l.op).hom (hr x))
      have hκ := (read_restrict M U a s k ((j y).le.trans hV) (r y)).symm.trans
        (congrArg (M.presheaf.map k.op).hom (hr y))
      have he : l ≫ j x = k ≫ j y := Subsingleton.elim _ _
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at hℓ hκ
      exact hℓ.trans ((congrArg (fun d : H ⟶ V => M.presheaf.map d.op z) he).trans hκ.symm)
  refine ⟨t,?_⟩
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf,M.isSheaf⟩
  change read M U a s V hV t = z
  refine F.eq_of_locally_eq' W V j hCov _ _ fun x => ?_
  exact (read_restrict M U a s (j x) hV t).trans
    ((congrArg (read M U a s (W x) ((j x).le.trans hV)) (ht x)).trans (hr x))

include ha hI in
/-- The actual ideal-times-module sheaf has the frame with ambient
basis `a • s` on this same open. -/
theorem exists_actualIdealTimesModule_regular_frame
    (e : (show U.val.toScheme.Modules from SheafOfModules.unit U.val.toScheme.ringCatSheaf) ≅
      M.restrict U.val.ι) :
    ∃ t : Γ(P I M,U.val),
      (productInclusion I M).app U.val t = a • ambientCompatibleFrameSection M U.val e ∧
      ∀ (V : X.Opens) (hV : V ≤ U.val), Function.Bijective
        (fun r : Γ(X,V) => r • (P I M).presheaf.map (homOfLE hV).op t) := by
  let s := ambientCompatibleFrameSection M U.val e
  have hM := ambientCompatibleFrameSection_bijective M U.val e
  have hMem : a ∈ I.sections U.val := by
    rw [I.sections_eq_ideal U,hI]
    exact Ideal.subset_span (Set.mem_singleton a)
  obtain ⟨t,ht⟩ := lift_product I M U.val a hMem s
  refine ⟨t,ht,?_⟩
  intro V hV
  have hRead (r : Γ(X,V)) :
      (productInclusion I M).app V (r • (P I M).presheaf.map (homOfLE hV).op t) =
        read M U a s V hV r := by
    have hNat := ConcreteCategory.congr_hom
      ((productInclusion I M).mapPresheaf.naturality (homOfLE hV).op) t
    rw [Scheme.Modules.Hom.app_smul]
    change r • (productInclusion I M).app V ((P I M).presheaf.map (homOfLE hV).op t) = _
    have hi : (productInclusion I M).app V ((P I M).presheaf.map (homOfLE hV).op t) =
        M.presheaf.map (homOfLE hV).op ((productInclusion I M).app U.val t) := hNat
    simp only [hi,ht,M.map_smul,read]
  refine ⟨?_,?_⟩
  · intro r r' h
    exact read_injective I M U a ha hI s hM V hV
      ((hRead r).symm.trans (((congrArg ((productInclusion I M).app V).hom) h).trans (hRead r')))
  · intro v
    obtain ⟨r,hr⟩ := actualProduct_multiple_on_subopen I M U a ha hI s hM V hV v
    exact ⟨r,inclusion_app_injective I M V ((hRead r).trans hr)⟩

end EPI.ActualIdealTimesRegularFrame
