import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! Actual local coefficient of a pulled linear combination in the
actual pulled frame. The family is indexed in the native scheme
universe; its finite roster can remain the original Fin n. This
separates the genuine local section computation from all rational
function-field algebra, without modifying the marked section. -/
namespace EPI.NativePulledLineCombinationLocalUnit
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

private theorem restrict_pullback_top {X X' : Scheme.{u}} (g : X' ⟶ X)
    (T : X.Modules) (U : X.Opens) (t : Γ(T,⊤)) :
    ((Scheme.Modules.pullback g).obj T).presheaf.map (g ⁻¹ᵁ U).leTop.op
      (g.pullbackSections T ⊤ t) =
      g.pullbackSections T U (T.presheaf.map U.leTop.op t) := by
  let V := g ⁻¹ᵁ U
  have he : ((TopologicalSpace.Opens.map g.base).map U.leTop : V ⟶ ⊤) =
      V.leTop := Subsingleton.elim _ _
  calc
    _ = ((Scheme.Modules.pullback g).obj T).presheaf.map
        ((TopologicalSpace.Opens.map g.base).map U.leTop).op (g.pullbackSections T ⊤ t) :=
      congrArg (fun v : V ⟶ ⊤ =>
        ((Scheme.Modules.pullback g).obj T).presheaf.map v.op (g.pullbackSections T ⊤ t)) he.symm
    _ = _ := g.pullbackSections_restrict T ⊤ U.leTop t

private theorem restrict_pulled_ratio {X X' : Scheme.{u}} (g : X' ⟶ X)
    (B : InvertibleSheaf X) {ι : Type u} (b : ι → Γ(B.obj,⊤)) (j i : ι) :
    let U := B.obj.nonvanishingLocus (b j)
    ((Scheme.Modules.pullback g).obj B.obj).presheaf.map (g ⁻¹ᵁ U).leTop.op
      (g.pullbackSections B.obj ⊤ (b i)) =
      (g.app U).hom (B.sectionRatio b j i) •
        g.pullbackSections B.obj U (B.obj.presheaf.map U.leTop.op (b j)) := by
  intro U
  have hEq : B.sectionRatio b j i • B.obj.presheaf.map U.leTop.op (b j) =
      B.obj.presheaf.map U.leTop.op (b i) := B.sectionRatio_smul b j i
  calc
    _ = g.pullbackSections B.obj U (B.obj.presheaf.map U.leTop.op (b i)) :=
      restrict_pullback_top g B.obj U (b i)
    _ = g.pullbackSections B.obj U
        (B.sectionRatio b j i • B.obj.presheaf.map U.leTop.op (b j)) :=
      congrArg (g.pullbackSections B.obj U) hEq.symm
    _ = _ := (g.pullbackSections B.obj U).map_smulₛₗ _ _

private theorem restrict_base_scalar {L : Type u} [Field L] {Y : Scheme.{u}}
    [Y.Over (Spec (CommRingCat.of L))] (T : Y.Modules) (V : Y.Opens)
    (c : L) (t : Γ(T,⊤)) :
    T.presheaf.map V.leTop.op (c • t) =
      (Y.baseRingToStructurePresheaf L).app (op V) c • T.presheaf.map V.leTop.op t := by
  calc
    _ = T.presheaf.map V.leTop.op
        ((Y.baseRingToStructurePresheaf L).app (op ⊤) c • t) :=
      congrArg (T.presheaf.map V.leTop.op)
        (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul L Y T c t)
    _ = _ := presheaf_map_baseRingToStructurePresheaf_smul L T V.leTop c t

/-- The actual local coefficient of the supplied combination belongs
to the basic open at the supplied point when that same combination
generates there. No rational readback or Cartier scalar extension is
part of this step. -/
theorem actual_native_pulled_line_combination_local_unit
    {L : Type u} [Field L] {n : ℕ}
    {X X' : Scheme.{u}} [X'.Over (Spec (CommRingCat.of L))]
    (g : X' ⟶ X) (B : InvertibleSheaf X) {ι : Type u}
    (b : ι → Γ(B.obj,⊤)) (j j₀ : ι) (r : Fin n → ι) (c : Fin n → L)
    (x : X') (hFrame : g x ∈ B.obj.nonvanishingLocus (b j)) :
    let T' := (Scheme.Modules.pullback g).obj B.obj
    let pb (t : Γ(B.obj,⊤)) : Γ(T',⊤) := g.pullbackSections B.obj ⊤ t
    let s : Γ(T',⊤) := pb (b j₀) + ∑ i : Fin n, c i • pb (b (r i))
    let U := B.obj.nonvanishingLocus (b j)
    let V := g ⁻¹ᵁ U
    let A : Γ(X',V) := (g.app U).hom (B.sectionRatio b j j₀) +
      ∑ i : Fin n, (X'.baseRingToStructurePresheaf L).app (op V) (c i) *
        (g.app U).hom (B.sectionRatio b j (r i))
    x ∈ T'.nonvanishingLocus s → x ∈ X'.basicOpen A := by
  classical
  intro T' pb s U V A hS
  let _ : SheafOfModules.isInvertible X B.obj := B.property
  let _ : SheafOfModules.isInvertible X' T' := inferInstanceAs
    (SheafOfModules.isInvertible X' ((Scheme.Modules.pullback g).obj B.obj))
  let rest := T'.presheaf.map V.leTop.op
  let frame : Γ(T',V) := g.pullbackSections B.obj U (B.obj.presheaf.map U.leTop.op (b j))
  let q : Γ(X,U) →+* Γ(X',V) := (g.app U).hom
  let a (i : ι) : Γ(X,U) := B.sectionRatio b j i
  let scalarU (z : L) : Γ(X',V) := (X'.baseRingToStructurePresheaf L).app (op V) z
  have hRestC (i : ι) : rest (pb (b i)) = q (a i) • frame :=
    restrict_pulled_ratio g B b j i
  have hRestScalar (z : L) (t : Γ(T',⊤)) :
      rest (z • t) = scalarU z • rest t :=
    restrict_base_scalar T' V z t
  have hTerm (i : Fin n) :
      rest (c i • pb (b (r i))) = (scalarU (c i) * q (a (r i))) • frame := by
    rw [hRestScalar,hRestC,mul_smul]
  have hRestS : rest s = A • frame := by
    calc
      _ = rest (pb (b j₀)) + ∑ i : Fin n, rest (c i • pb (b (r i))) := by
        change rest (pb (b j₀) + ∑ i : Fin n, c i • pb (b (r i))) = _
        rw [map_add,map_sum]
      _ = q (a j₀) • frame + ∑ i : Fin n, (scalarU (c i) * q (a (r i))) • frame := by
        rw [hRestC]
        congr 1
        exact Finset.sum_congr rfl fun i _ => hTerm i
      _ = _ := by
        change _ = (q (a j₀) + ∑ i : Fin n, scalarU (c i) * q (a (r i))) • frame
        rw [add_smul,Finset.sum_smul]
  have hLoc : T'.nonvanishingLocus (rest s) = V ⊓ T'.nonvanishingLocus s :=
    nonvanishingLocus_map V.leTop s
  have hNV : x ∈ T'.nonvanishingLocus (rest s) := by
    rw [hLoc]
    exact ⟨hFrame,hS⟩
  have hLoc' : T'.nonvanishingLocus (rest s) =
      X'.basicOpen A ⊓ T'.nonvanishingLocus frame :=
    (congrArg (fun t : Γ(T',V) => T'.nonvanishingLocus t) hRestS).trans
      (nonvanishingLocus_smul A frame)
  rw [hLoc'] at hNV
  exact hNV.1

end
end EPI.NativePulledLineCombinationLocalUnit
