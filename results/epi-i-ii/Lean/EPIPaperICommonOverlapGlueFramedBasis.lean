import EPIPaperICommonOverlapRelativePowerBasis

/-! I, §7.5. Compatible formulas using arbitrarily many frames on a basis of opens determine a single local isomorphism. -/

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
/-! I, §7.5. Formulas on framed affine opens suffice to identify sections. -/
variable {I : X.Opens → Type u} {T : X.Opens}

/-- A basis of opens with extra data on each member. Different
choices of frames on the same open are permitted. -/
def BasisBelow (U : X.Opens) (I : X.Opens → Type u) : Prop :=
  ∀ W ≤ U, ∀ x ∈ W, ∃ V : X.Opens, V ≤ W ∧ x ∈ V ∧ Nonempty (I V)

theorem BasisBelow.detect (d : BasisBelow U I) (h : W ≤ U) {s z : Γ(M,W)}
    (a : ∀ (V : X.Opens) (i : V ⟶ W) (_ : I V), shrink M i s = shrink M i z) :
    s = z := by
  apply TopCat.Presheaf.IsSheaf.section_ext M.isSheaf
  intro x k
  obtain ⟨V,v,r,⟨t⟩⟩ := d W h x k
  exact ⟨V,v,r,a V (homOfLE v) t⟩

structure IsoBasis (M N : X.Modules) (U : X.Opens) (I : X.Opens → Type u) where
  cover : BasisBelow U I
  app : ∀ {W : X.Opens}, W ≤ U → I W →
    (sectionsFunctor W).obj M ≃ₗ[Γ(X,W)] (sectionsFunctor W).obj N
  natural : ∀ {V W : X.Opens} (h : W ≤ U) (a : I W) (i : V ⟶ W) (b : I V) (s : Γ(M,W)),
    app (i.le.trans h) b (shrink M i s) = shrink N i (app h a s)

def IsoBasis.symm (b : IsoBasis M N U I) : IsoBasis N M U I where
  cover := b.cover
  app h a := (b.app h a).symm
  natural h a i v s := by
    apply (b.app _ v).injective
    exact (LinearEquiv.apply_symm_apply _ _).trans
      ((b.natural h a i v _).trans
        (congrArg (shrink N i) ((b.app h a).apply_symm_apply s))).symm
end

section
/-! I, §7.5. Assemble sections from compatible formulas on a basis, allowing repeated presentations. -/
variable {I : X.Opens → Type u} {T : X.Opens}
variable (b : IsoBasis M N U I)

theorem IsoBasis.piece (h : W ≤ U) (s : Γ(M,W)) (j : V ⟶ W) (a : I V)
    (i : T ⟶ V) (v : I T) (l : T ⟶ W) :
    shrink N i (b.app (j.le.trans h) a (shrink M j s)) =
      b.app (l.le.trans h) v (shrink M l s) :=
  (b.natural _ a i v _).symm.trans
    (congrArg (b.app (l.le.trans h) v) (nested M s j i l))

theorem IsoBasis.solve (h : W ≤ U) (s : Γ(M,W)) :
    ∃ z : Γ(N,W), ∀ (V : X.Opens) (j : V ⟶ W) (a : I V),
      shrink N j z = b.app (j.le.trans h) a (shrink M j s) := by
  let J := Σ V : X.Opens, {_a : I V // V ≤ W}
  let D : J → X.Opens := fun i => i.1
  let f : ∀ i, D i ⟶ W := fun i => homOfLE i.2.property
  have k : W ≤ ⨆ i, D i := by
    intro x w
    obtain ⟨V,v,r,⟨a⟩⟩ := b.cover W h x w
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V,a,v⟩,r⟩
  let y : ∀ i, Γ(N,D i) := fun i => b.app ((f i).le.trans h) i.2.val (shrink M (f i) s)
  have r : TopCat.Presheaf.IsCompatible N.presheaf D y := by
    intro i j
    refine b.cover.detect ((inf_le_left.trans (f i).le).trans h) ?_
    intro A t a
    let v := homOfLE (inf_le_left : D i ⊓ D j ≤ D i)
    let u := homOfLE (inf_le_right : D i ⊓ D j ≤ D j)
    let l := t ≫ v ≫ f i
    exact (nested N (y i) v t (t ≫ v)).trans
      ((b.piece h s (f i) i.2.val (t ≫ v) a l).trans
        ((b.piece h s (f j) j.2.val (t ≫ u) a l).symm.trans
          (nested N (y j) u t (t ≫ u)).symm))
  let B : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  obtain ⟨z,t,_⟩ := B.existsUnique_gluing' D W f k y r
  exact ⟨z,fun V j a => t ⟨V,a,j.le⟩⟩
end

section
/-! I, §7.5. The sectionwise assembly is additive, linear and commutes with restriction. -/
variable {I : X.Opens → Type u} {T : X.Opens}
variable (b : IsoBasis M N U I)

def IsoBasis.act (h : W ≤ U) (s : Γ(M,W)) : Γ(N,W) := (b.solve h s).choose

theorem IsoBasis.read (h : W ≤ U) (s : Γ(M,W)) (j : V ⟶ W) (a : I V) :
    shrink N j (b.act h s) = b.app (j.le.trans h) a (shrink M j s) :=
  (b.solve h s).choose_spec _ j a

def IsoBasis.map : MapOn M N U where
  app h :=
    { toFun := b.act h
      map_add' := by
        intro y z
        apply b.cover.detect h
        intro V j a
        refine (b.read h _ j a).trans ?_
        let w := b.app (j.le.trans h) a
        exact (congrArg w ((shrink M j).map_add y z)).trans ((w.map_add _ _).trans
          ((congrArg₂ (· + ·) (b.read h y j a).symm (b.read h z j a).symm).trans
            ((shrink N j).map_add _ _).symm))
      map_smul' := by
        intro r z
        apply b.cover.detect h
        intro V j a
        refine (b.read h _ j a).trans ?_
        let w := b.app (j.le.trans h) a
        exact (congrArg w ((shrink M j).map_smulₛₗ r z)).trans ((w.map_smul _ _).trans
          ((congrArg (res j.le r • ·) (b.read h z j a).symm).trans
            ((shrink N j).map_smulₛₗ r _).symm)) }
  natural h j z := by
    apply b.cover.detect (j.le.trans h)
    intro V i a
    exact (b.read (j.le.trans h) (shrink M j z) i a).trans
      ((congrArg (b.app (i.le.trans (j.le.trans h)) a) (nested M z j i (i ≫ j))).trans
        ((b.read h z (i ≫ j) a).symm.trans (nested N (b.act h z) j i (i ≫ j)).symm))
end

section
/-! I, §7.5. The glued equivalence acts by the specified formula on every framed open. -/
variable {I : X.Opens → Type u} {T : X.Opens}
variable (b : IsoBasis M N U I)

theorem IsoBasis.left (h : W ≤ U) (s : Γ(M,W)) :
    b.symm.act h (b.act h s) = s := by
  apply b.cover.detect h
  intro V j a
  exact (b.symm.read h _ j a).trans
    ((congrArg (b.app (j.le.trans h) a).symm (b.read h _ j a)).trans ((b.app (j.le.trans h) a).symm_apply_apply _))

def IsoBasis.iso : IsoOn M N U :=
  IsoOn.ofMap b.map (fun _ h =>
    ⟨Function.LeftInverse.injective (b.left h),
      Function.RightInverse.surjective (b.symm.left h)⟩)

theorem IsoBasis.iso_apply (h : W ≤ U) (a : I W) (z : Γ(M,W)) :
    b.iso.app h z = b.app h a z := by
  have e (P : X.Modules) (s : Γ(P,W)) : shrink P (𝟙 W) s = s := by
    change P.presheaf.map (𝟙 (op W)) s = _
    rw [P.presheaf.map_id]
    rfl
  exact (e N (b.act h z)).symm.trans
    ((b.read h z (𝟙 W) a).trans (congrArg (b.app h a) (e M z)))
end

section
/-! I, §7.5. Check the overlap formula only on affine subopens. -/
variable {I : X.Opens → Type u} {T : X.Opens}

theorem affine_basis (U : X.Opens) :
    BasisBelow U (fun V => ULift.{u} (PLift (IsAffineOpen V))) := by
  intro W _ x k
  obtain ⟨V,a,h,l⟩ := exists_isAffineOpen_mem_and_subset k
  exact ⟨V,l,h,⟨⟨⟨a⟩⟩⟩⟩

theorem IsoOn.glue_affine (c : U ⊔ O = ⊤) (f : IsoOn M N U) (g : IsoOn M N O)
    (e : ∀ (W : X.Opens) (_ : IsAffineOpen W) (h : W ≤ U) (v : W ≤ O) (s : Γ(M,W)),
      f.app h s = g.app v s) :
    ∃ φ : M ≅ N, (∀ (W : X.Opens) (h : W ≤ U) (s : Γ(M,W)), φ.hom.app W s = f.app h s) ∧
      (∀ (W : X.Opens) (v : W ≤ O) (s : Γ(M,W)), φ.hom.app W s = g.app v s) := by
  refine IsoOn.glue c f g ?_
  intro W h v s
  refine (affine_basis U).detect h (M:=N) ?_
  intro T j a
  exact (f.natural h j s).symm.trans
    ((e T a.down.down (j.le.trans h) (j.le.trans v) (shrink M j s)).trans (g.natural v j s))
end

end
end EPI.FastChain.Overlap
