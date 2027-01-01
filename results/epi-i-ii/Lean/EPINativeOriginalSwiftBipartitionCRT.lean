import EPINativeOriginalSwiftInternalVertexConormalProfile
import BiranIINativeLocalClosedMarkedHigherCohomology
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

/-! The actual old/bridge bipartition of the original fast fibre,
its literal marked double-point overlaps, and the three actual
closed-pullpush line product isomorphisms. This is an unconditional
geometric and native sheaf comparison, not a numerical graph row. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.ExceptionalWeight
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.RadialChart hiding principal
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Smoothing

open EPI.Incidence.Coble.SeamAffine
variable {Y : Scheme.{u}} {F : Expansion K 11} {E : Expansion K 1}
variable {p : Y ⟶ BlowCenter.Surface W} {q : Y ⟶ SpecOf (Polys (PowerSeries K))}


open EPI.Incidence.Coble.ModifiedCentre (Presentation swiftStrict gentleStrict)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal swiftBridge gentleBridge)
open EPI.Incidence.Coble.SplitSections (excluded omitted)
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable [CharZero K] [IsAlgClosed K]

open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.CenterMeet (residue)
variable {j : Ten} {z : Fin 2 → K} {i : Fin 2}

open EPI.Incidence.Coble.OldNodes (factor star plane fast slow)
open EPI.Incidence.Coble.ModifiedCentre (seam Old)
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.FiberEquation (center)
variable {x : SpecOf K ⟶ (FiberEquation.center V).subscheme}

open EPI.Incidence.Coble.SpecialNode (fastLabel)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}

open EPI.Incidence.Coble.SpecialUnion (swiftJoin gentleJoin swiftPiece gentlePiece)
open TauCeti.AlgebraicGeometry (InvertibleSheaf projectiveLine)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_toInvertibleSheaf_congr mk_toInvertibleSheaf_mul eulerDegree_mk eulerDegree_mul_of_smooth)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

open EPI.Incidence.Coble.Thickness (diskMap)
open TauCeti.AlgebraicGeometry.LineBundleClass
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

open EPI.Incidence.Coble.ModifiedCentre (actual_swift_strict_cartier actual_swift_model_conormal_component_class)
open TauCeti.AlgebraicGeometry (LineBundleClass)

open EPI.Incidence.Coble.SpecialUnion (parametrization)
open EPI.Incidence.Coble.ModifiedCentre (actual_swift_old_exceptional_vertex_conormal_degree)

open CategoryTheory.MonoidalCategory
open BiranII.NativeClosedLineDiagram BiranII.NativeLocalClosedMarkedHigherCohomology
open EPI.ActualOpenDualFrame
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)

private theorem actual_swift_closed_ranges_comax {Y Z U : Scheme.{u}}
    (p : Y ⟶ U) (q : Z ⟶ U) [IsClosedImmersion p] [IsClosedImmersion q]
    (hd : Disjoint (Set.range p) (Set.range q)) : p.ker ⊔ q.ker = ⊤ := by
  apply (support_eq_bot_iff _).mp
  rw [support_sup]
  apply le_antisymm _ bot_le
  intro x hx
  have h0 : x ∈ p.ker.support := hx.1
  have h1 : x ∈ q.ker.support := hx.2
  have h0' : x ∈ Set.range p := (TwoBranches.support_range p).le h0
  have h1' : x ∈ Set.range q := (TwoBranches.support_range q).le h1
  exact (Set.disjoint_left.mp hd h0' h1').elim

theorem actual_swift_bipartition_native_CRT
    (o : Old a h) (g : Diagram a h ψ θ) :
    let O : Option (Fin 9) → (AlphaActualSecond V t).IdealSheafData :=
      fun i => actualSwiftVertexIdeal a h ψ (.inl i)
    let B : Fin 11 → (AlphaActualSecond V t).IdealSheafData :=
      fun j => actualSwiftVertexIdeal a h ψ (.inr j)
    let P : Marked.Label → (AlphaActualSecond V t).IdealSheafData :=
      fun α => (swiftPoint a h α).ker
    let I := ⨅ i, O i
    let J := ⨅ j, B j
    let M := (actual_swift_strict_cartier a h).toInvertibleSheaf.obj
    swiftStrict V t ⊔ SpecialUnion.special V t = I ⊓ J ∧
    ∃ hS : I ⊔ J = ⨅ α, P α,
      (∀ j : Fin 11, I ⊔ B j = P (j.castAdd 11) ⊓ P (j.natAdd 11)) ∧
      Pairwise (fun i j => O i ⊔ O j = ⊤) ∧
      Pairwise (fun i j => B i ⊔ B j = ⊤) ∧
      Pairwise (fun i j => P i ⊔ P j = ⊤) ∧
      (∃ eO : nativePushPullLine I.subschemeι M ≅
        ∏ᶜ (fun i => nativePushPullLine (O i).subschemeι M),
        ∀ i, eO.hom ≫ Pi.π (fun j => nativePushPullLine (O j).subschemeι M) i =
          actualClosedLineRestriction (show I ≤ O i from iInf_le O i) M) ∧
      (∃ eB : nativePushPullLine J.subschemeι M ≅
        ∏ᶜ (fun i => nativePushPullLine (B i).subschemeι M),
        ∀ i, eB.hom ≫ Pi.π (fun j => nativePushPullLine (B j).subschemeι M) i =
          actualClosedLineRestriction (show J ≤ B i from iInf_le B i) M) ∧
      (∃ eP : nativePushPullLine (I ⊔ J).subschemeι M ≅
        ∏ᶜ (fun i => nativePushPullLine (P i).subschemeι M),
        ∀ i, eP.hom ≫ Pi.π (fun j => nativePushPullLine (P j).subschemeι M) i =
          actualClosedLineRestriction (show I ⊔ J ≤ P i from hS.le.trans (iInf_le P i)) M) := by
  intro O B P I J M
  let : IsLocallyNoetherian (Surface W) := BlowCenter.noetherian W
  let : IsClosedImmersion (centerIn V t) := alpha_actual_second_center_closed (V:=V) h
  have hIndex : I = ⨅ j : Ten, (swiftPiece a h j).ker := by
    apply le_antisymm
    · apply le_iInf
      intro j
      obtain ⟨i,rfl⟩ := OldNodes.position.surjective j
      exact iInf_le O i
    · apply le_iInf
      intro i
      exact iInf_le (fun j : Ten => (swiftPiece a h j).ker) (OldNodes.position i)
  have hBridge : swiftBridge V t = J := g.swift.kernel rfl
  have hWhole : swiftStrict V t ⊔ SpecialUnion.special V t = I ⊓ J :=
    g.fast_union.trans (congrArg (fun D => D ⊓ J) hIndex.symm)
  have hIold : I = swiftStrict V t ⊔ oldIdeal a h :=
    hIndex.trans (SpecialUnion.swift_old o).symm
  have hPair (j : Fin 11) : I ⊔ B j = P (j.castAdd 11) ⊓ P (j.natAdd 11) := by
    have hj : swiftStrict V t ≤ B j := g.swift.inside j
    calc
      _ = (swiftStrict V t ⊔ oldIdeal a h) ⊔ B j :=
        congrArg (fun Z => Z ⊔ B j) hIold
      _ = oldIdeal a h ⊔ B j := by
        apply le_antisymm
        · exact sup_le (sup_le (hj.trans le_sup_right) le_sup_left) le_sup_right
        · exact sup_le_sup_right le_sup_right _
      _ = _ := g.pairs j
  have hOldGround : alphaActualSecondOldLift a h ≫ (diskMap V t ≫ CurveEuler.fieldMap K) =
      BlowCenter.family (specialList e) := CurveEuler.old_ground a h
  have hg : seam a h ≫ (diskMap V t ≫ CurveEuler.fieldMap K) = OldNodes.ground V := by
    rw [ModifiedCentre.seam,Category.assoc,hOldGround]
  let : IsClosedImmersion (seam a h) := SpecialUnion.seam_closed a h
  have cut := (OldNodes.labelled o).1.image (seam a h)
    (diskMap V t ≫ CurveEuler.fieldMap K) hg
  have hS : I ⊔ J = ⨅ α, P α := by
    calc
      _ = swiftJoin a h := by rw [hIndex,← hBridge]
      _ = ((swiftStrict V t).comap (seam a h)).map (seam a h) := (SpecialUnion.images o).1.symm
      _ = _ := cut.inf
  have hOldSep : Pairwise (fun i j => O i ⊔ O j = ⊤) := by
    intro i j hij
    let : IsClosedImmersion (swiftPiece a h (OldNodes.position i)) :=
      (SpecialUnion.embeddings a h).1 _
    let : IsClosedImmersion (swiftPiece a h (OldNodes.position j)) :=
      (SpecialUnion.embeddings a h).1 _
    exact actual_swift_closed_ranges_comax _ _
      (TwoBranches.separate_old a h _ _ (OldNodes.position.injective.ne hij))
  have hBridgeSep : Pairwise (fun i j => B i ⊔ B j = ⊤) := by
    intro i j hij
    let : IsClosedImmersion (ψ i) := g.swift.closed _
    let : IsClosedImmersion (ψ j) := g.swift.closed _
    exact actual_swift_closed_ranges_comax _ _ (g.swift.disjoint hij)
  have hPointSep : Pairwise (fun i j => P i ⊔ P j = ⊤) := cut.separate
  have hFrames : HasNativeCofinalFrames M := by
    intro U x hx
    obtain ⟨V',_,hxV,hVU,hV⟩ :=
      Scheme.Modules.exists_isAffineOpen_mem_trivialization_le M hx
    exact ⟨V',hVU,hxV,hV⟩
  refine ⟨hWhole,hS,hPair,hOldSep,hBridgeSep,hPointSep,?_,?_,?_⟩
  · exact actual_native_disjoint_closed_line_product_iso I O rfl
      (fun i => iInf_le O i) hOldSep M hFrames
  · exact actual_native_disjoint_closed_line_product_iso J B rfl
      (fun i => iInf_le B i) hBridgeSep M hFrames
  · exact actual_native_disjoint_closed_line_product_iso (I ⊔ J) P hS
      (fun i => hS.le.trans (iInf_le P i)) hPointSep M hFrames

end
end EPI.Incidence.Coble.RulingPoint
