import BiranIIOriginalFirstCenterRelativeGlued
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Colimit morphisms of the literal original first-Rees tag diagram.
The only non-identity source transitions start at off-center tags. Their
compatibility follows from the target's actual off-center cartesian chart
whose map to its base open is an isomorphism. This retains every original
marked tag and off-center refinement; it is not a replacement gluing. -/
namespace BiranII.OriginalFirstTagOffCartesianGlue
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open BiranII.OriginalFirstCenterRelativeIndex
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_off_cartesian_lifts_unique
    {O C Z S T : Scheme.{u}} (a : C ⟶ O) (b : C ⟶ Z) (i : O ⟶ S) (q : Z ⟶ S)
    (h : IsPullback a b i q) [IsIso a]
    (t : T ⟶ O) (r s : T ⟶ Z)
    (hr : t ≫ i = r ≫ q) (hs : t ≫ i = s ≫ q) :
    r = s := by
  let rLift := h.lift t r hr
  let sLift := h.lift t s hs
  have hL : rLift = sLift := (cancel_mono a).mp
    ((h.lift_fst t r hr).trans (h.lift_fst t s hs).symm)
  exact (h.lift_snd t r hr).symm.trans
    ((congrArg (fun x : T ⟶ C => x ≫ b) hL).trans (h.lift_snd t s hs))

theorem actual_original_first_tag_colimit_desc_of_off_cartesian
    {X S Z O C : Scheme.{u}} {ι : Type w}
    {U : ι → X.Opens} {W : X.Opens}
    (F : FirstCenterTag U W ⥤ Scheme.{u}) [HasColimit F]
    (q : colimit F ⟶ X) (e : X ⟶ S) (q' : Z ⟶ S)
    (a : C ⟶ O) (b : C ⟶ Z) (i : O ⟶ S)
    (h : IsPullback a b i q') [IsIso a]
    (l : ∀ j : FirstCenterTag U W, F.obj j ⟶ Z)
    (hBase : ∀ j, l j ≫ q' = colimit.ι F j ≫ (q ≫ e))
    (hFactor : ∀ R : {V : X.Opens // V ≤ W},
      ∃ t : F.obj ⟨Sum.inr R⟩ ⟶ O, t ≫ i = l ⟨Sum.inr R⟩ ≫ q') :
    ∃ f : colimit F ⟶ Z, (∀ j, colimit.ι F j ≫ f = l j) ∧ f ≫ q' = q ≫ e := by
  let c : Cocone F :=
    { pt := Z
      ι :=
        { app := l
          naturality := by
            intro j j' m
            change F.map m ≫ l j' = l j ≫ 𝟙 Z
            rw [Category.comp_id]
            rcases j with ⟨x | R⟩
            · rcases j' with ⟨y | R'⟩
              · have hxy : x = y := m.le
                subst y
                have hm : m = 𝟙 _ := Subsingleton.elim _ _
                rw [hm,F.map_id,Category.id_comp]
              · exact (show False from m.le).elim
            · have hCom : (F.map m ≫ l j') ≫ q' = l ⟨Sum.inr R⟩ ≫ q' := by
                calc
                  _ = F.map m ≫ (l j' ≫ q') := Category.assoc _ _ _
                  _ = F.map m ≫ (colimit.ι F j' ≫ (q ≫ e)) :=
                    congrArg (fun f => F.map m ≫ f) (hBase j')
                  _ = (F.map m ≫ colimit.ι F j') ≫ (q ≫ e) :=
                    (Category.assoc _ _ _).symm
                  _ = colimit.ι F ⟨Sum.inr R⟩ ≫ (q ≫ e) :=
                    congrArg (fun f => f ≫ (q ≫ e)) (colimit.w F m)
                  _ = _ := (hBase ⟨Sum.inr R⟩).symm
              obtain ⟨t,ht⟩ := hFactor R
              exact actual_off_cartesian_lifts_unique a b i q' h t
                (F.map m ≫ l j') (l ⟨Sum.inr R⟩) (ht.trans hCom.symm) ht } }
  have hOn (j : FirstCenterTag U W) : colimit.ι F j ≫ colimit.desc F c = l j :=
    colimit.ι_desc c j
  refine ⟨colimit.desc F c,hOn,?_⟩
  apply colimit.hom_ext
  intro j
  calc
    _ = (colimit.ι F j ≫ colimit.desc F c) ≫ q' := (Category.assoc _ _ _).symm
    _ = l j ≫ q' := congrArg (fun f => f ≫ q') (hOn j)
    _ = _ := hBase j

/-! This is the kernel transport needed for the literal original strict
surface image: its defining arrow is not necessarily a closed immersion.
The domain iso and target iso come from the actual zero-cut/open restriction,
so map and comap of the old actual defining arrow are used directly. -/
theorem actual_kernel_comap_of_isomorphic_arrows
    {X Y A B : Scheme.{u}} (e : X ≅ Y) (d : A ≅ B)
    (r : A ⟶ X) (s : B ⟶ Y)
    (h : r ≫ e.hom = d.hom ≫ s) :
    s.ker.comap e.hom = r.ker := by
  have hMap : r.ker.map e.hom = s.ker :=
    (map_ker r e.hom).trans
      ((congrArg (fun f : A ⟶ Y => f.ker) h).trans (Scheme.Hom.ker_comp_of_isIso d.hom s))
  rw [← hMap]
  apply le_antisymm
  · exact comap_map_le _ _
  · have hInv : r.ker.comap e.inv ≤ r.ker.map e.hom := by
      rw [le_map_iff_comap_le,← comap_comp,Iso.hom_inv_id,comap_id]
    have hPull : (r.ker.comap e.inv).comap e.hom ≤
        (r.ker.map e.hom).comap e.hom := comap_mono e.hom hInv
    rw [← comap_comp,Iso.hom_inv_id,comap_id] at hPull
    exact hPull

end
end BiranII.OriginalFirstTagOffCartesianGlue
