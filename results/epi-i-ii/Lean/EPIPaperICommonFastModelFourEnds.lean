import EPIPaperICommonFastModelPathJunctions

/-! I, §7.1. The actual tree decomposition and the ordered four reduced traces on the original root. -/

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
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}
open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}
open FastContacts RulingPoint TauCeti.AlgebraicGeometry.Chow
open EPI.Mixed EPI.Elliptic
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
    {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}
open SpecialUnion (parametrization)
variable (o : Old a h) (l : LabelFrame.Atlas V) (d : ModifiedFamily.Simultaneous a h)
  (r : CurveField.Rational V) (g : Diagram a h ψ θ)
attribute [local instance] CurveEuler.groundOver
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

section
/-! I, §7.1. Disjointness of the two closed chains and the two actual marked traces of the long chain. -/
include o l g in
theorem separated_paths : longPath a h ψ ⊔ shortPath a h ψ = ⊤ := by
  apply paths_separate
    (f:=fun i => actualSwiftVertexIdeal a h ψ (longVertices (actualSwiftLongInternalOrder i)))
    (g:=fun j => actualSwiftVertexIdeal a h ψ (shortVertices (actualSwiftShortInternalOrder j)))
    (n:=14) (m:=4)
  intro i _ j _
  have p : actualSwiftLongInternalOrder i ≠ 0 := Fin.ne_of_val_ne (by
    change min (i+1) 15 ≠ 0
    omega)
  have q : actualSwiftShortInternalOrder j ≠ 0 := Fin.ne_of_val_ne (by
    change min (j+1) 5 ≠ 0
    omega)
  exact actual_swift_vertex_intersection_of_no_join o g.swift l _ _
    (fun e => p ((vertices_simple.2.2 _ _).mp e).1) (no_cross p q)

include o g in
theorem separated_marks :
    Pairwise (fun i j => (swiftPoint a h i).ker ⊔ (swiftPoint a h j).ker = ⊤) := by
  obtain ⟨_,_,_,_,_,e,_⟩ := actual_swift_bipartition_native_CRT o g
  exact e

include o l g in
theorem long_cut :
    actualSwiftVertexIdeal a h ψ lineV ⊔ longPath a h ψ =
      (swiftPoint a h (longWalk 0)).ker ⊓ (swiftPoint a h (longWalk 15)).ker := by
  apply trace_ends
    (f:=fun i => actualSwiftVertexIdeal a h ψ (longVertices (actualSwiftLongInternalOrder i)))
    (n:=14) (by decide)
  · exact actual_swift_vertex_intersection_of_join o g.swift l _ _ _ (consecutive.1 0)
  · exact actual_swift_vertex_intersection_of_join o g.swift l _ _ _ (swap_end (consecutive.1 15))
  · exact separated_marks o g (by decide +kernel)
  intro i hi w
  let z := actualSwiftLongInternalOrder i
  have a₁ : 1 < z.val := by change 1 < min (i+1) 15;omega
  have b₁ : z.val < 15 := by change min (i+1) 15 < 15;omega
  have c : (0 : Fin 16) ≠ z := Fin.ne_of_val_ne (by simp;omega)
  refine actual_swift_vertex_intersection_of_no_join o g.swift l _ _
    (vertices_simple.1.ne c) ?_
  intro edge
  rcases root_neighbours edge with ⟨k,u,v⟩|⟨k,u,_⟩
  · have h' : z = k := vertices_simple.1 u
    subst k
    omega
  exact c ((vertices_simple.2.2 _ _).mp u).1.symm
end

section
/-! I, §7.1. The full intersection is precisely the four original marked ends in ordered pairs. -/
include o l g in
theorem short_cut :
    actualSwiftVertexIdeal a h ψ lineV ⊔ shortPath a h ψ =
      (swiftPoint a h (shortWalk 0)).ker ⊓ (swiftPoint a h (shortWalk 5)).ker := by
  apply trace_ends
    (f:=fun i => actualSwiftVertexIdeal a h ψ (shortVertices (actualSwiftShortInternalOrder i)))
    (n:=4) (by decide)
  · exact actual_swift_vertex_intersection_of_join o g.swift l _ _ _ (consecutive.2 0)
  · exact actual_swift_vertex_intersection_of_join o g.swift l _ _ _ (swap_end (consecutive.2 5))
  · exact separated_marks o g (by decide +kernel)
  intro i hi w
  let z := actualSwiftShortInternalOrder i
  have a₁ : 1 < z.val := by change 1 < min (i+1) 5;omega
  have b₁ : z.val < 5 := by change min (i+1) 5 < 5;omega
  have c : (0 : Fin 6) ≠ z := Fin.ne_of_val_ne (by simp;omega)
  refine actual_swift_vertex_intersection_of_no_join o g.swift l _ _
    (vertices_simple.2.1.ne c) ?_
  intro edge
  rcases root_neighbours edge with ⟨k,u,_⟩|⟨k,u,v⟩
  · exact c ((vertices_simple.2.2 _ _).mp u.symm).2.symm
  · have h' : z = k := vertices_simple.2.1 u
    subst k
    omega

def ends : Fin 4 → Marked.Label := ![longWalk 0,longWalk 15,shortWalk 0,shortWalk 5]

theorem ends_injective : Function.Injective ends := by
  intro i j
  exact (by decide +kernel : ∀ i j : Fin 4, ends i = ends j → i = j) _ _

include o l g in
theorem four_cut :
    actualSwiftVertexIdeal a h ψ lineV ⊔ (longPath a h ψ ⊓ shortPath a h ψ) =
      ⨅ j, (swiftPoint a h (ends j)).ker := by
  have H := separated_paths o l g
  rw [trace_disjoint (by
    apply top_unique
    exact H.ge.trans (sup_le_sup le_sup_right le_sup_right)),long_cut o l g,short_cut o l g]
  apply le_antisymm
  · apply le_iInf
    intro i
    fin_cases i
    · exact inf_le_left.trans inf_le_left
    · exact inf_le_left.trans inf_le_right
    · exact inf_le_right.trans inf_le_left
    · exact inf_le_right.trans inf_le_right
  exact le_inf (le_inf (iInf_le _ 0) (iInf_le _ 1)) (le_inf (iInf_le _ 2) (iInf_le _ 3))
end

section
/-! I, §7.1. The root and the two exceptional trees cover the entire scheme-theoretic special fibre. -/
theorem path_cover {X : Scheme.{u}} (F : Vertex → X.IdealSheafData)
    (I : X.IdealSheafData) :
    I ≤ F lineV ⊓ (path (fun i => F (longVertices (actualSwiftLongInternalOrder i))) 14 ⊓
      path (fun i => F (shortVertices (actualSwiftShortInternalOrder i))) 4) ↔
    ∀ v, I ≤ F v := by
  rw [le_inf_iff,le_inf_iff,le_path,le_path]
  refine ⟨?_,fun q => ⟨q _,fun i _ => q _,fun j _ => q _⟩⟩
  rintro ⟨p,a,b⟩ B
  rcases all_vertices B with ⟨i,rfl⟩|⟨i,rfl⟩
  · by_cases u : i = 0
    · rw [u,show longVertices 0 = lineV from rfl]
      exact p
    have v : actualSwiftLongInternalOrder (i.val-1) = i := by
      apply Fin.ext
      change min (i.val-1+1) 15 = i.val
      omega
    simpa only [v] using a (i.val-1) (by omega)
  by_cases u : i = 0
  · rw [u,show shortVertices 0 = lineV from rfl]
    exact p
  have v : actualSwiftShortInternalOrder (i.val-1) = i := by
    apply Fin.ext
    change min (i.val-1+1) 5 = i.val
    omega
  simpa only [v] using b (i.val-1) (by omega)

include g in
theorem whole :
    swiftStrict V t ⊔ SpecialUnion.special V t =
      actualSwiftVertexIdeal a h ψ lineV ⊓ (longPath a h ψ ⊓ shortPath a h ψ) := by
  rw [g.fast_union]
  apply le_antisymm
  · apply (path_cover (actualSwiftVertexIdeal a h ψ) _).mpr
    rintro (i|j)
    · exact inf_le_left.trans (iInf_le _ (OldNodes.position i))
    · exact inf_le_right.trans (iInf_le _ j)
  have z := (path_cover (actualSwiftVertexIdeal a h ψ) _).mp le_rfl
  refine le_inf (le_iInf ?_) (le_iInf ?_)
  · intro j
    obtain ⟨i,rfl⟩ := OldNodes.position.surjective j
    exact z (.inl i)
  exact fun j => z (.inr j)
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
