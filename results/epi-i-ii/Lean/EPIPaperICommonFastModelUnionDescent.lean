import EPIPaperICommonFastModelUnionHOne

/-! I, §7.1. Transport the closed union and all four marks from the ambient surface to the fast family. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}

section
/-! I, §7.1. Descend the scheme-theoretic union from the ambient surface to the actual family. -/
theorem same_intersection (v : X ⟶ S) [IsClosedImmersion v]
    (B D : S.IdealSheafData) (b : v.ker ≤ B) (d : v.ker ≤ D) :
    (B ⊓ D).comap v = B.comap v ⊓ D.comap v := by
  refine le_antisymm (le_inf (comap_mono v inf_le_left) (comap_mono v inf_le_right)) ?_
  let T := B.comap v ⊓ D.comap v
  have p : T.map v ≤ B ⊓ D := by
    refine le_inf ((map_mono v (show T ≤ B.comap v from inf_le_left)).trans ?_)
      ((map_mono v (show T ≤ D.comap v from inf_le_right)).trans ?_)
    · exact ((map_comap_of_isClosedImmersion B v).trans (sup_eq_left.mpr b)).le
    exact ((map_comap_of_isClosedImmersion D v).trans (sup_eq_left.mpr d)).le
  exact (comap_map_of_isClosedImmersion_comp T v).ge.trans (comap_mono v p)

theorem move_union (v : X ⟶ S) [IsClosedImmersion v] (i : Y ⟶ X) (j : Z ⟶ X)
    (g : C ⟶ X) (e : (g ≫ v).ker = (i ≫ v).ker ⊓ (j ≫ v).ker) :
    g.ker = i.ker ⊓ j.ker := by
  have p (T : Scheme.{u}) (a : T ⟶ X) : v.ker ≤ (a ≫ v).ker := by
    rw [le_ker_iff_comap_eq_bot,comap_comp,(v.ker.le_ker_iff_comap_eq_bot v).mp le_rfl,comap_bot]
  rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion g v,e,
    same_intersection v _ _ (p _ i) (p _ j),
    Scheme.Hom.comap_ker_comp_of_isClosedImmersion,Scheme.Hom.comap_ker_comp_of_isClosedImmersion]
end

section
/-! I, §7.1. The four actual labels pull back to pairwise disjoint rational sections on the original root. -/
theorem move_four (v : X ⟶ S) [IsClosedImmersion v]
    (i : Y ⟶ X) [IsClosedImmersion i] (j : Z ⟶ X)
    (π : S ⟶ Spec (.of K)) (p : Fin 4 → (Spec (.of K) ⟶ S))
    (e : (i ≫ v).ker ⊔ (j ≫ v).ker = ⨅ t, (p t).ker)
    (b : ∀ t, p t ≫ π = 𝟙 _) (sep : Pairwise (fun t u => (p t).ker ⊔ (p u).ker = ⊤)) :
    ∃ q : Fin 4 → (Spec (.of K) ⟶ Y),
      (∀ t, q t ≫ i ≫ v = p t) ∧ (∀ t, q t ≫ i ≫ v ≫ π = 𝟙 _) ∧
      Pairwise (fun t u => (q t).ker ⊔ (q u).ker = ⊤) ∧
      j.ker.comap i = ⨅ t, (q t).ker := by
  have a (t) : (i ≫ v).ker ≤ (p t).ker :=
    le_sup_left.trans (e.le.trans (iInf_le (fun u => (p u).ker) t))
  let q := fun t => IsClosedImmersion.lift (i ≫ v) (p t) (a t)
  have f (t) : q t ≫ i ≫ v = p t := IsClosedImmersion.lift_fac _ _ _
  have h (t) : (p t).ker.comap (i ≫ v) = (q t).ker := by
    rw [← f,Scheme.Hom.comap_ker_comp_of_isClosedImmersion]
  have w : Pairwise (fun t u => (q t).ker ⊔ (q u).ker = ⊤) := by
    intro t u z
    rw [← h,← h,← comap_sup,sep z,comap_top]
  refine ⟨q,f,fun t => by rw [← Category.assoc i,← Category.assoc,f,b],w,?_⟩
  have k : ((i ≫ v).ker ⊔ (j ≫ v).ker).comap (i ≫ v) = j.ker.comap i := by
    rw [comap_sup,((i ≫ v).ker.le_ker_iff_comap_eq_bot _).mp le_rfl,bot_sup_eq,
      comap_comp,Scheme.Hom.comap_ker_comp_of_isClosedImmersion]
  rw [← k,e,← MarkLine.Points.product sep,comap_prod,← MarkLine.Points.product w]
  exact Finset.prod_congr rfl (fun t _ => h t)
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
