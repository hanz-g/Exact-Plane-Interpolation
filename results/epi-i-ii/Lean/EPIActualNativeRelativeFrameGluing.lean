import EPIActualNativeSectionFrameRestrictionIdentity

/-! Relative-open native frame gluing. Compatible genuine native
generators on a cover of any actual open give a single basis generator
on that same open, not just a glued section. Scalar gluing uses the
actual structure sheaf and actual module presheaf. -/
noncomputable section
namespace EPI.ActualNativeRelativeFrameGluing
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeSectionSubopenFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
variable {X : Scheme.{u}} (M : X.Modules)
private theorem res_comp {T V U : X.Opens} (j : T ⟶ V) (k : V ⟶ U)
    (l : T ⟶ U) (s : Γ(M,U)) :
    M.presheaf.map j.op (M.presheaf.map k.op s) = M.presheaf.map l.op s :=
  (ConcreteCategory.congr_hom (M.presheaf.map_comp k.op j.op) s).symm.trans
    (congrArg (fun f : T ⟶ U => M.presheaf.map f.op s) (Subsingleton.elim (j≫k) l))

private def read (U : X.Opens) (s : Γ(M,U)) (V : X.Opens) (hV : V≤U) (r : Γ(X,V)) :
    Γ(M,V) := r • M.presheaf.map (homOfLE hV).op s

private theorem read_restrict {U : X.Opens} (s : Γ(M,U)) {V T : X.Opens}
    (j : T ⟶ V) (hV : V≤U) (r : Γ(X,V)) :
    M.presheaf.map j.op (read M U s V hV r) =
      read M U s T (j.le.trans hV) (X.presheaf.map j.op r) :=
  (M.map_smul j r (M.presheaf.map (homOfLE hV).op s)).trans
    (congrArg ((X.presheaf.map j.op r) • ·)
      (res_comp M j (homOfLE hV) (homOfLE (j.le.trans hV)) s))

/-- BasisOn itself is a local property on arbitrary ambient open U. -/
theorem actual_native_basis_of_cover
    {ι : Type w} (U : X.Opens) (s : Γ(M,U)) (C : ι → X.Opens)
    (hU : ∀ i, C i≤U) (hC : U≤⨆ i, C i)
    (hB : ∀ i, BasisOn M (C i) (M.presheaf.map (homOfLE (hU i)).op s)) :
    BasisOn M U s := by
  classical
  intro V hV
  let D (i : ι) := V ⊓ C i
  let j (i : ι) : D i ⟶ V := homOfLE inf_le_left
  have hCov : V≤⨆ i,D i := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hC (hV hx))
    exact Opens.mem_iSup.mpr ⟨i,⟨hx,hi⟩⟩
  have hLoc (i : ι) (T : X.Opens) (hT : T≤C i) :
      Function.Bijective (read M U s T (hT.trans (hU i))) := by
    have hr := res_comp M (homOfLE hT) (homOfLE (hU i)) (homOfLE (hT.trans (hU i))) s
    have he : (fun r : Γ(X,T) => r • M.presheaf.map (homOfLE hT).op
        (M.presheaf.map (homOfLE (hU i)).op s)) = read M U s T (hT.trans (hU i)) :=
      funext (fun r => congrArg (r • ·) hr)
    exact (congrArg Function.Bijective he).mp (hB i T hT)
  change Function.Bijective (read M U s V hV)
  constructor
  · intro a b hab
    refine X.sheaf.eq_of_locally_eq' D V j hCov a b fun i => ?_
    apply (hLoc i (D i) inf_le_right).1
    exact (read_restrict M s (j i) hV a).symm.trans
      ((congrArg (M.presheaf.map (j i).op).hom hab).trans
        (read_restrict M s (j i) hV b))
  · intro z
    have hLocal (i : ι) : ∃ r : Γ(X,D i),
        read M U s (D i) ((j i).le.trans hV) r = M.presheaf.map (j i).op z :=
      (hLoc i (D i) inf_le_right).2 (M.presheaf.map (j i).op z)
    choose r hr using hLocal
    obtain ⟨t,ht,_⟩ : ∃! t : Γ(X,V), ∀ i : ι, X.presheaf.map (j i).op t = r i :=
      X.sheaf.existsUnique_gluing' D V j hCov r fun i k => by
        let H := D i ⊓ D k
        let l : H ⟶ D i := homOfLE inf_le_left
        let m : H ⟶ D k := homOfLE inf_le_right
        change X.presheaf.map l.op (r i) = X.presheaf.map m.op (r k)
        apply (hLoc i H (l.le.trans inf_le_right)).1
        have hℓ := (read_restrict M s l ((j i).le.trans hV) (r i)).symm.trans
          (congrArg (M.presheaf.map l.op).hom (hr i))
        have hm := (read_restrict M s m ((j k).le.trans hV) (r k)).symm.trans
          (congrArg (M.presheaf.map m.op).hom (hr k))
        exact hℓ.trans ((res_comp M l (j i) (l≫j i) z).trans
          ((res_comp M m (j k) (l≫j i) z).symm.trans hm.symm))
    refine ⟨t,?_⟩
    let S : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf,M.isSheaf⟩
    exact S.eq_of_locally_eq' D V j hCov _ _ (fun i =>
      (read_restrict M s (j i) hV t).trans
        ((congrArg (read M U s (D i) ((j i).le.trans hV)) (ht i)).trans (hr i)))

theorem exists_native_relative_basis_of_compatible_cover
    {ι : Type w} (U : X.Opens) (C : ι → X.Opens) (hU : ∀ i, C i≤U)
    (hC : U≤⨆ i,C i) (s : ∀ i, Γ(M,C i)) (hB : ∀ i, BasisOn M (C i) (s i))
    (hEq : ∀ i j,
      M.presheaf.map (homOfLE (inf_le_left : C i⊓C j≤C i)).op (s i) =
      M.presheaf.map (homOfLE (inf_le_right : C i⊓C j≤C j)).op (s j)) :
    ∃ t : Γ(M,U), (∀ i, M.presheaf.map (homOfLE (hU i)).op t=s i) ∧ BasisOn M U t := by
  let S : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf,M.isSheaf⟩
  obtain ⟨t,ht,_⟩ := S.existsUnique_gluing' C U (fun i => homOfLE (hU i)) hC s hEq
  refine ⟨t,ht,actual_native_basis_of_cover M U t C hU hC ?_⟩
  exact fun i => (congrArg (BasisOn M (C i)) (ht i)).mpr (hB i)

end EPI.ActualNativeRelativeFrameGluing
