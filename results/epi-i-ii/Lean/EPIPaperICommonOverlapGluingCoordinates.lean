import EPIPaperICommonOverlapGlueFramedBasis
import EPIPaperICommonCoarseMatrixOnMarkedComplement

/-! I, §7.5. Two compatible systems of coordinates on subopens yield a single global frame with prescribed restrictions. -/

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
/-! I, §7.5. Glue compatible changes on a cover of an arbitrary open, retaining their two restrictions. -/
open CategoryTheory.Limits
variable {T : X.Opens}

abbrev Piece (U O W : X.Opens) := ULift.{u} (PLift (W ≤ U) ⊕ PLift (W ≤ O))

theorem pieces (e : T ≤ U ⊔ O) : BasisBelow T (Piece U O) := by
  intro W h x hx
  rcases e (h hx) with k | k
  · exact ⟨W ⊓ U,inf_le_left,⟨hx,k⟩,⟨⟨.inl ⟨inf_le_right⟩⟩⟩⟩
  exact ⟨W ⊓ O,inf_le_left,⟨hx,k⟩,⟨⟨.inr ⟨inf_le_right⟩⟩⟩⟩

def choosePiece (a : IsoOn M N U) (b : IsoOn M N O) (p : Piece U O W) :
    (sectionsFunctor W).obj M ≃ₗ[Γ(X,W)] (sectionsFunctor W).obj N :=
  Sum.elim (fun h => a.app h.down) (fun h => b.app h.down) p.down

def joinPieces (e : T ≤ U ⊔ O) (a : IsoOn M N U) (b : IsoOn M N O)
    (q : ∀ {W : X.Opens} (i : W ≤ U) (j : W ≤ O) (s : Γ(M,W)), a.app i s = b.app j s) :
    IsoBasis M N T (Piece U O) where
  cover := pieces e
  app _ p := choosePiece a b p
  natural h p i v s := by
    rcases p with ⟨⟨⟨k⟩⟩ | ⟨⟨k⟩⟩⟩ <;> rcases v with ⟨⟨⟨l⟩⟩ | ⟨⟨l⟩⟩⟩
    · exact a.natural k i s
    · exact (q (i.le.trans k) l _).symm.trans (a.natural k i s)
    · exact (q l (i.le.trans k) _).trans (b.natural k i s)
    exact b.natural k i s
end

section
/-! I, §7.5. View compatible linear coordinates as an isomorphism with the free sheaf. -/
open CategoryTheory.Limits
variable {T : X.Opens}

structure LocalRows (M : X.Modules) (U : X.Opens) (ι : Type) where
  row : ∀ {W : X.Opens}, W ≤ U → (sectionsFunctor W).obj M ≃ₗ[Γ(X,W)] (ι → Γ(X,W))
  natural : ∀ {W V : X.Opens} (h : W ≤ U) (j : V ⟶ W) (s : Γ(M,W)),
    row (j.le.trans h) (shrink M j s) = baseMap j ∘ row h s

abbrev freeOn (X : Scheme.{u}) (ι : Type) := ∏ᶜ fun _ : ι => unit X

def freeRows (W : X.Opens) (ι : Type) :
    (sectionsFunctor W).obj (freeOn X ι) ≃ₗ[Γ(X,W)] (ι → Γ(X,W)) :=
  components (fun _ : ι => unit X) W

theorem freeRows_res (s : Γ(freeOn X ι,W)) (j : V ⟶ W) :
    freeRows V ι (shrink _ j s) = baseMap j ∘ freeRows W ι s :=
  funext fun i => component_shrink (fun _ : ι => unit X) s j i

def LocalRows.iso (r : LocalRows M U ι) : IsoOn M (freeOn X ι) U where
  app h := (r.row h).trans (freeRows _ ι).symm
  natural h j s := by
    apply (freeRows _ ι).injective
    erw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,r.natural,
      freeRows_res,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

theorem LocalRows.read (r : LocalRows M U ι) (h : W ≤ U) (s : Γ(M,W)) :
    freeRows W ι (r.iso.app h s) = r.row h s :=
  (freeRows W ι).apply_symm_apply _
end

section
/-! I, §7.5. Compatible coordinates give an ordinary basis with prescribed restrictions on both opens. -/
open CategoryTheory.Limits
variable {T : X.Opens}
open LineCover (Frame)
variable [Fintype ι] [DecidableEq ι]

theorem basis_of_rows (r : IsoOn M (freeOn X ι) T) :
    ∃ G : Frame M T ι, ∀ {W : X.Opens} (j : W ⟶ T) (i : ι),
      freeRows W ι (r.app j.le (shrink M j (G i))) = Pi.single i 1 := by
  let E := (r.app le_rfl).trans (freeRows T ι)
  let G := (Pi.basisFun Γ(X,T) ι).map E.symm
  have e (i : ι) : freeRows T ι (r.app le_rfl (G i)) = Pi.single i 1 := by
    change E (E.symm ((Pi.basisFun Γ(X,T) ι) i)) = _
    rw [LinearEquiv.apply_symm_apply]
    simp
  refine ⟨G,?_⟩
  intro W j i
  erw [r.natural le_rfl j (G i),freeRows_res,e]
  funext k
  simp [Pi.single_apply,apply_ite (baseMap j)]

theorem LocalRows.glue (a : LocalRows M U ι) (b : LocalRows M O ι)
    (l : U ≤ T) (r : O ≤ T) (c : T ≤ U ⊔ O)
    (q : ∀ {W : X.Opens} (i : W ≤ U) (j : W ≤ O) (s : Γ(M,W)), a.row i s = b.row j s) :
    ∃ G : Frame M T ι,
      (∀ i, a.row le_rfl (shrink M (homOfLE l) (G i)) = Pi.single i 1) ∧
      (∀ i, b.row le_rfl (shrink M (homOfLE r) (G i)) = Pi.single i 1) := by
  have v {W : X.Opens} (i : W ≤ U) (j : W ≤ O) (s : Γ(M,W)) :
      a.iso.app i s = b.iso.app j s :=
    (freeRows W ι).injective ((a.read i s).trans ((q i j s).trans (b.read j s).symm))
  let D := joinPieces c a.iso b.iso v
  obtain ⟨G,h⟩ := basis_of_rows D.iso
  refine ⟨G,fun i => ?_,fun i => ?_⟩
  · have p := h (homOfLE l) i
    erw [D.iso_apply l ⟨.inl ⟨le_rfl⟩⟩] at p
    exact (a.read le_rfl _).symm.trans p
  have p := h (homOfLE r) i
  erw [D.iso_apply r ⟨.inr ⟨le_rfl⟩⟩] at p
  exact (b.read le_rfl _).symm.trans p
end

end
end EPI.FastChain.Overlap
