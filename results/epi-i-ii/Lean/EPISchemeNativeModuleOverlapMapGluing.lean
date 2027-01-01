import EPIActualNativeModuleCommonImage

/-! Glue linear maps specified on all subopens of a cover to one
actual Scheme.Modules morphism. This neither assumes local lifts
into a bigger module nor changes the ambient scalar action. -/
noncomputable section
namespace EPI.SchemeNativeModuleOverlapMapGluing
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
variable {X : Scheme.{u}} {M N : X.Modules} {ι : Type v}

structure CompatibleLinearMaps (C : ι → X.Opens) (M N : X.Modules) where
  on : ∀ i (V : X.Opens), V ≤ C i → Γ(M,V) →ₗ[Γ(X,V)] Γ(N,V)
  restrict : ∀ i {V W : X.Opens} (j : V ⟶ W) (hV : V ≤ C i) (hW : W ≤ C i)
    (s : Γ(M,W)), on i V hV (M.presheaf.map j.op s) =
      N.presheaf.map j.op (on i W hW s)
  agree : ∀ i j (V : X.Opens) (hi : V ≤ C i) (hj : V ≤ C j) (s : Γ(M,V)),
    on i V hi s = on j V hj s

variable (C : ι → X.Opens) (hC : (⨆ i, C i) = ⊤) (L : CompatibleLinearMaps C M N)

private abbrev piece (U : X.Opens) (i : ι) : X.Opens := U ⊓ C i
private abbrev ιPiece (U : X.Opens) (i : ι) : piece C U i ⟶ U := homOfLE inf_le_left

include hC in
private theorem pieces_cover (U : X.Opens) : U ≤ ⨆ i, piece C U i := by
  intro x hx
  have ht : x ∈ ⨆ i, C i := hC.ge (Opens.mem_top x)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ht
  exact Opens.mem_iSup.mpr ⟨i,⟨hx,hi⟩⟩

include hC in
private theorem pieces_ext (U : X.Opens) (s t : Γ(N,U))
    (h : ∀ i, N.presheaf.map (ιPiece C U i).op s = N.presheaf.map (ιPiece C U i).op t) :
    s = t := by
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨N.presheaf,N.isSheaf⟩
  exact F.eq_of_locally_eq' (piece C U) U (ιPiece C U) (pieces_cover C hC U) s t h

include hC in
private theorem exists_glued_value (U : X.Opens) (s : Γ(M,U)) :
    ∃! t : Γ(N,U), ∀ i,
      N.presheaf.map (ιPiece C U i).op t =
        L.on i (piece C U i) inf_le_right (M.presheaf.map (ιPiece C U i).op s) := by
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨N.presheaf,N.isSheaf⟩
  exact F.existsUnique_gluing' (piece C U) U (ιPiece C U) (pieces_cover C hC U) _
    fun i j => by
      let V := piece C U i ⊓ piece C U j
      let k : V ⟶ piece C U i := homOfLE inf_le_left
      let l : V ⟶ piece C U j := homOfLE inf_le_right
      have ki : V ≤ C i := k.le.trans inf_le_right
      have lj : V ≤ C j := l.le.trans inf_le_right
      have e : k ≫ ιPiece C U i = l ≫ ιPiece C U j := Subsingleton.elim _ _
      change N.presheaf.map k.op (L.on i (piece C U i) inf_le_right
        (M.presheaf.map (ιPiece C U i).op s)) =
        N.presheaf.map l.op (L.on j (piece C U j) inf_le_right
          (M.presheaf.map (ιPiece C U j).op s))
      rw [← L.restrict i k ki inf_le_right, ← L.restrict j l lj inf_le_right,
        EPI.NativeSectionNaturality.restrict_comp M k (ιPiece C U i), EPI.NativeSectionNaturality.restrict_comp M l (ιPiece C U j), e]
      exact L.agree i j V ki lj _

private def gluedValue (U : X.Opens) (s : Γ(M,U)) : Γ(N,U) :=
  Classical.choose (exists_glued_value C hC L U s)

private theorem gluedValue_read (U : X.Opens) (s : Γ(M,U)) (i : ι) :
    N.presheaf.map (ιPiece C U i).op (gluedValue C hC L U s) =
      L.on i (piece C U i) inf_le_right (M.presheaf.map (ιPiece C U i).op s) :=
  (Classical.choose_spec (exists_glued_value C hC L U s)).1 i

private theorem gluedValue_naturality {V W : X.Opens} (j : V ⟶ W) (s : Γ(M,W)) :
    gluedValue C hC L V (M.presheaf.map j.op s) =
      N.presheaf.map j.op (gluedValue C hC L W s) := by
  apply pieces_ext C hC
  intro i
  let k : piece C V i ⟶ piece C W i := homOfLE (inf_le_inf j.le le_rfl)
  have e : ιPiece C V i ≫ j = k ≫ ιPiece C W i := Subsingleton.elim _ _
  calc
    _ = L.on i (piece C V i) inf_le_right (M.presheaf.map (ιPiece C V i).op
          (M.presheaf.map j.op s)) := gluedValue_read C hC L V _ i
    _ = L.on i (piece C V i) inf_le_right (M.presheaf.map k.op
          (M.presheaf.map (ιPiece C W i).op s)) := by
        rw [EPI.NativeSectionNaturality.restrict_comp M (ιPiece C V i) j, EPI.NativeSectionNaturality.restrict_comp M k (ιPiece C W i), e]
    _ = N.presheaf.map k.op (L.on i (piece C W i) inf_le_right
          (M.presheaf.map (ιPiece C W i).op s)) := L.restrict i k _ _ _
    _ = _ := by
        rw [← gluedValue_read C hC L W s i, EPI.NativeSectionNaturality.restrict_comp N k (ιPiece C W i),
          EPI.NativeSectionNaturality.restrict_comp N (ιPiece C V i) j, e]

private def gluedLinear (U : X.Opens) : Γ(M,U) →ₗ[Γ(X,U)] Γ(N,U) where
  toFun := gluedValue C hC L U
  map_add' s t := by
    apply pieces_ext C hC
    intro i
    rw [gluedValue_read C hC L U (s+t) i, map_add (N.presheaf.map (ιPiece C U i).op).hom,
      gluedValue_read C hC L U s i, gluedValue_read C hC L U t i,
      map_add (M.presheaf.map (ιPiece C U i).op).hom, map_add]
  map_smul' r s := by
    apply pieces_ext C hC
    intro i
    change N.presheaf.map (ιPiece C U i).op (gluedValue C hC L U (r • s)) =
      N.presheaf.map (ιPiece C U i).op (r • gluedValue C hC L U s)
    rw [gluedValue_read C hC L U (r • s) i, Scheme.Modules.map_smul M,
      Scheme.Modules.map_smul N, gluedValue_read C hC L U s i, _root_.map_smul]

def glueNative : M ⟶ N where
  val.app U := by
    letI : CommRing (X.ringCatSheaf.obj.obj U) := inferInstanceAs (CommRing (X.presheaf.obj U))
    exact ModuleCat.ofHom (gluedLinear C hC L U.unop)
  val.naturality {U V} j := by
    ext s
    change gluedValue C hC L V.unop (M.presheaf.map j s) =
      N.presheaf.map j (gluedValue C hC L U.unop s)
    exact gluedValue_naturality C hC L j.unop s

theorem glueNative_app_on_arbitrary_subopen (i : ι) (V : X.Opens) (hi : V ≤ C i)
    (s : Γ(M,V)) : (glueNative C hC L).app V s = L.on i V hi s := by
  let k : piece C V i ⟶ V := ιPiece C V i
  let j : V ⟶ piece C V i := homOfLE (le_inf le_rfl hi)
  have e' : j ≫ k = 𝟙 V := Subsingleton.elim _ _
  have hkr (t : Γ(N,V)) : N.presheaf.map j.op (N.presheaf.map k.op t) = t :=
    (EPI.NativeSectionNaturality.restrict_comp N j k t).trans
      ((congrArg (fun i : V ⟶ V => N.presheaf.map i.op t) e').trans
        (ConcreteCategory.congr_hom (N.presheaf.map_id (op V)) t))
  change gluedValue C hC L V s = _
  calc
    _ = N.presheaf.map j.op (N.presheaf.map k.op (gluedValue C hC L V s)) := (hkr _).symm
    _ = N.presheaf.map j.op (L.on i (piece C V i) inf_le_right (M.presheaf.map k.op s)) :=
      congrArg (N.presheaf.map j.op).hom (gluedValue_read C hC L V s i)
    _ = L.on i V hi (M.presheaf.map j.op (M.presheaf.map k.op s)) := (L.restrict i j hi inf_le_right _).symm
    _ = _ := by
      rw [EPI.NativeSectionNaturality.restrict_comp M j k,e']
      exact congrArg (L.on i V hi) (ConcreteCategory.congr_hom (M.presheaf.map_id (op V)) s)

end EPI.SchemeNativeModuleOverlapMapGluing
