import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! Match two actual line sections on the same spatial triple point.
The isomorphism is constructed from the two native pulled sections
themselves, using the full scheme-theoretic fat point (not just its
reduced residue). This is the pole gluing parameter θ needed for the
actual selected motion. -/
namespace EPI.NativeTriplePointMatchSections
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

theorem actual_native_triple_point_match_sections
    (k : Type u) [Field k] {X : Scheme.{u}}
    (q : Spec (.of k) ⟶ X) [IsClosedImmersion q]
    (M L : InvertibleSheaf X) (m : Γ(M.obj,⊤)) (l : Γ(L.obj,⊤))
    (hm : q (IsLocalRing.closedPoint k) ∈ M.obj.nonvanishingLocus m)
    (hl : q (IsLocalRing.closedPoint k) ∈ L.obj.nonvanishingLocus l) :
    let E := q.ker^3
    let j := E.subschemeι
    ∃ θ : (Scheme.Modules.pullback j).obj M.obj ≅
        (Scheme.Modules.pullback j).obj L.obj,
      θ.hom.app ⊤ (j.pullbackSectionsLE M.obj ⊤ ⊤ j.preimage_top.ge m) =
        j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge l := by
  let E := q.ker^3
  let j := E.subschemeι
  let z : X := q (IsLocalRing.closedPoint k)
  have hRange : Set.range q = ({z} : Set X) :=
    Set.range_eq_singleton (fun x => congrArg q (Subsingleton.elim x (IsLocalRing.closedPoint k)))
  have hClosed : IsClosed ({z} : Set X) := hRange ▸ q.isClosedEmbedding.isClosed_range
  have hSupp : (E.support : Set X) = {z} := by
    change ((q.ker^3).support : Set X) = {z}
    rw [support_pow _ 3 (by decide),Scheme.Hom.support_ker,hRange,hClosed.closure_eq]
  have hj (y : E.subscheme) : j y = z := by
    have h : j y ∈ (E.support : Set X) := E.range_subschemeι ▸ Set.mem_range_self y
    rw [hSupp,Set.mem_singleton_iff] at h
    exact h
  have hTop (A : InvertibleSheaf X) (s : Γ(A.obj,⊤))
      (hs : z ∈ A.obj.nonvanishingLocus s) :
      ((Scheme.Modules.pullback j).obj A.obj).nonvanishingLocus
        (j.pullbackSectionsLE A.obj ⊤ ⊤ j.preimage_top.ge s) = ⊤ := by
    calc
      _ = j ⁻¹ᵁ A.obj.nonvanishingLocus s :=
        j.nonvanishingLocus_pullbackSectionsLE_top s
      _ = ⊤ := by
        apply top_unique
        intro y _
        change j y ∈ A.obj.nonvanishingLocus s
        exact (hj y).symm ▸ hs
  let M' : E.subscheme.Modules := (Scheme.Modules.pullback j).obj M.obj
  let L' : E.subscheme.Modules := (Scheme.Modules.pullback j).obj L.obj
  let m' : Γ(M',⊤) := j.pullbackSectionsLE M.obj ⊤ ⊤ j.preimage_top.ge m
  let l' : Γ(L',⊤) := j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge l
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible E.subscheme M' := by
    dsimp [M']
    infer_instance
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible E.subscheme L' := by
    dsimp [L']
    infer_instance
  have hGen {A : E.subscheme.Modules}
      [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible E.subscheme A]
      (a : Γ(A,⊤)) (ha : A.nonvanishingLocus a = ⊤) :
      IsIso (A.unitHomEquivTop.symm a) := by
    change IsIso (A.unitHomEquiv.symm (A.sectionsEquivTop.symm a))
    apply TauCeti.SheafOfModules.isIso_unitHomEquiv_symm
    intro W
    rw [PresheafOfModules.sections.eval, Scheme.Modules.sectionsEquivTop_symm_val]
    exact (Scheme.Modules.le_nonvanishingLocus_iff a (𝟙 ⊤)).mp
      (le_of_eq ha.symm) W.unop W.unop.leTop
  let U : E.subscheme.Modules := SheafOfModules.unit E.subscheme.ringCatSheaf
  let fM : U ⟶ M' := M'.unitHomEquivTop.symm m'
  let fL : U ⟶ L' := L'.unitHomEquivTop.symm l'
  let : IsIso fM := hGen m' (hTop M m hm)
  let : IsIso fL := hGen l' (hTop L l hl)
  let eM : U ≅ M' := asIso fM
  let eL : U ≅ L' := asIso fL
  let θ : M' ≅ L' := eM.symm ≪≫ eL
  have hComp : eM.hom ≫ θ.hom = eL.hom := eM.hom_inv_id_assoc eL.hom
  have hm' : M'.unitHomEquivTop eM.hom = m' := by
    change M'.unitHomEquivTop (M'.unitHomEquivTop.symm m') = m'
    exact M'.unitHomEquivTop.apply_symm_apply m'
  have hl' : L'.unitHomEquivTop eL.hom = l' := by
    change L'.unitHomEquivTop (L'.unitHomEquivTop.symm l') = l'
    exact L'.unitHomEquivTop.apply_symm_apply l'
  refine ⟨θ,?_⟩
  change θ.hom.app ⊤ m' = l'
  calc
    θ.hom.app ⊤ m' = θ.hom.app ⊤ (M'.unitHomEquivTop eM.hom) :=
      congrArg (fun a : Γ(M',⊤) => θ.hom.app ⊤ a) hm'.symm
    _ = L'.unitHomEquivTop (eM.hom ≫ θ.hom) :=
      (unitHomEquivTop_comp M' eM.hom θ.hom).symm
    _ = L'.unitHomEquivTop eL.hom :=
      congrArg (fun f : U ⟶ L' => L'.unitHomEquivTop f) hComp
    _ = l' := hl'

end
end EPI.NativeTriplePointMatchSections
