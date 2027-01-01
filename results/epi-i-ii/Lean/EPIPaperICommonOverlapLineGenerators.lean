import EPIPaperICommonOverlapLineConstruction

/-! I, §§7–8. Invert the projections on the section one. The second generator equals the prescribed unit times the first, on the actual overlap. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}

section
/-! Inverting the chart projection on the function one gives a generator, with all its subopen trivializations. -/
def read (p : M ⟶ chart U) (W : X.Opens) (s : Γ(M,W)) : Γ(X,slot U W) :=
  p.app W s

theorem read_natural (p : M ⟶ chart U) (i : V ⟶ W) (s : Γ(M,W)) :
    read p V (M.presheaf.map i.op s) =
      res (slot_mono (le_refl U) i.le) (read p W s) :=
  Hom.naturality_apply p i s

theorem read_smul (p : M ⟶ chart U) (r : Γ(X,W)) (s : Γ(M,W)) :
    read p W (r • s) = res (in_base U W) r * read p W s :=
  (((sectionsFunctor W).map p).hom.map_smul r s).trans (chart_smul r _)

theorem read_bijective (p : M ⟶ chart U) (w : IsIso ((sectionsFunctor W).map p)) :
    Function.Bijective (read p W) :=
  ConcreteCategory.bijective_of_isIso ((sectionsFunctor W).map p)

theorem read_frame (p : M ⟶ chart U) (t : ∀ W ≤ U, IsIso ((sectionsFunctor W).map p)) :
    ∃ e : LineFrame M U, read p U e.section₀ = 1 := by
  obtain ⟨s,hs⟩ := (read_bijective p (t U le_rfl)).surjective 1
  refine ⟨⟨s,?_⟩,hs⟩
  intro W i
  have b := read_bijective p (t W i.le)
  rw [← Function.Bijective.of_comp_iff' b _]
  have eq : read p W ∘ (fun r : Γ(X,W) => r • M.presheaf.map i.op s) =
      res (in_base U W) := by
    funext r
    rw [Function.comp_apply,read_smul,read_natural,hs,map_one,mul_one]
  rw [eq]
  exact bijective_of_equal _ ((slot_eq _ _).trans (inf_eq_right.mpr i.le))
end

section
/-! The second generator equals the prescribed unit times the first generator on the overlap, with the sign fixed at the level of actual restricted sections. -/
theorem read_one {p : M ⟶ chart U} {s : Γ(M,U)} (e : read p U s = 1) (i : W ⟶ U) :
    read p W (M.presheaf.map i.op s) = 1 := by
  rw [read_natural,e,map_one]

theorem compatibility {f : Γ(X,U ⊓ O)} (s : Γ(line f,W)) :
    res (slot_mono (inf_le_left : U ⊓ O ≤ U) (le_refl W)) (read (left f) W s) =
      res (in_open (U ⊓ O) W) f *
        res (slot_mono (inf_le_right : U ⊓ O ≤ O) (le_refl W)) (read (right f) W s) := by
  have k := ConcreteCategory.congr_hom ((sectionsFunctor W).congr_map (overlap_square f).w) s
  rw [Functor.map_comp,Functor.map_comp] at k
  rw [← one_mul (res _ (read (left f) W s)),
    ← map_one (res (in_open (U ⊓ O) W))]
  exact k

theorem line_transition {f : Γ(X,U ⊓ O)} (u : IsUnit f) {a : Γ(line f,U)} {b : Γ(line f,O)}
    (l : read (left f) U a = 1) (r : read (right f) O b = 1)
    (i : U ⊓ O ⟶ U) (j : U ⊓ O ⟶ O) :
    (line f).presheaf.map j.op b = f • (line f).presheaf.map i.op a := by
  apply (read_bijective _ (left_iso u i.le)).injective
  apply (bijective_of_equal
    (slot_mono (inf_le_left : U ⊓ O ≤ U) (le_refl (U ⊓ O))) (by
      rw [slot_eq,slot_eq,inf_idem,inf_eq_right.mpr inf_le_left])).injective
  rw [compatibility,read_one r j,map_one,read_smul,read_one l i,mul_one,mul_one,trans]

theorem with_frames {f : Γ(X,U ⊓ O)} (u : IsUnit f) :
    ∃ (a : LineFrame (line f) U) (b : LineFrame (line f) O),
      (line f).presheaf.map (SplitChart.right U O).op b.section₀ =
        f • (line f).presheaf.map (SplitChart.left U O).op a.section₀ := by
  obtain ⟨a,e⟩ := read_frame (left f) (fun _ => left_iso u)
  obtain ⟨b,w⟩ := read_frame (right f) (fun _ => right_iso f)
  exact ⟨a,b,line_transition u e w _ _⟩
end

end
end EPI.FastChain.Overlap
