import EPIPaperICommonFastModelLineDescent
import EPIPaperICommonFastModelOpenAroundForest
import EPIPaperICommonDescentFibreDichotomy

/-! I, §7.2. The original scalar and determinant lines are products of coarse pullbacks and explicit signed horizontal divisors. -/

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
/-! I, §7.2. The scheme-theoretic forest contains every internal component. -/
open ProjCoordinates (space ground)
variable {x : MarkedFamily A a h}
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    {y : Contracted p (baseMap (swiftStrict V t) (diskMap V t))}
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsClosedImmersion k]
variable (u : OriginalFrame x y ψ k b)

theorem forest_le_vertex (v : Vertex) (e : v ≠ lineV) :
    forest a h ψ ≤ actualSwiftVertexIdeal a h ψ v := by
  have l : ∀ i ≤ 14, forest a h ψ ≤ actualSwiftVertexIdeal a h ψ
      (longVertices (actualSwiftLongInternalOrder i)) :=
    le_path.mp (show forest a h ψ ≤ longPath a h ψ from inf_le_left)
  have r : ∀ i ≤ 4, forest a h ψ ≤ actualSwiftVertexIdeal a h ψ
      (shortVertices (actualSwiftShortInternalOrder i)) :=
    le_path.mp (show forest a h ψ ≤ shortPath a h ψ from inf_le_right)
  rcases all_vertices v with ⟨i,rfl⟩|⟨i,rfl⟩
  · have c : i ≠ 0 := fun u => e (u ▸ (show longVertices (0 : Fin 16) = lineV from rfl))
    have a : actualSwiftLongInternalOrder (i.val-1) = i := by
      apply Fin.ext
      change min (i.val-1+1) 15 = i.val
      omega
    simpa only [a] using l (i.val-1) (by omega)
  have c : i ≠ 0 := fun u => e (u ▸ (show shortVertices (0 : Fin 6) = lineV from rfl))
  have a : actualSwiftShortInternalOrder (i.val-1) = i := by
    apply Fin.ext
    change min (i.val-1+1) 5 = i.val
    omega
  simpa only [a] using r (i.val-1) (by omega)

omit [IsClosedImmersion k] in
theorem OriginalFrame.on_forest {p : (swiftStrict V t).subscheme}
    (v : Vertex) (e : v ≠ lineV) (m : p ∈ Set.range (u.C.line v)) :
    (swiftStrict V t).subschemeι p ∈ ((forest a h ψ).support : Set (AlphaActualSecond V t)) := by
  apply support_antitone (forest_le_vertex (a:=a) (h:=h) (ψ:=ψ) v e)
  rw [← u.images v]
  obtain ⟨z,rfl⟩ := m
  exact (u.C.line v ≫ (swiftStrict V t).subschemeι).range_subset_ker_support ⟨z,rfl⟩
end

section
/-! I, §7.2. Descend the residual class through the original contraction. -/
open ProjCoordinates (space ground)
variable {x : MarkedFamily A a h}
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    {y : Contracted p (baseMap (swiftStrict V t) (diskMap V t))}
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsClosedImmersion k]
variable (u : OriginalFrame x y ψ k b)
open EPI.FastChain.LineCover (origin_closed)

include o l d r g u in
theorem OriginalFrame.descends (q : IsPullback k b y.base (origin K))
    (B : LineBundleClass (swiftStrict V t).subscheme)
    (h₀ : OnPart (swiftStrict V t).subschemeι B (forest a h ψ)) :
    ∃ L : LineBundleClass y.target, LineBundleClass.pullback y.c L = B := by
  have := y.contraction
  have := y.proper
  obtain ⟨U,_,i,e⟩ := frame_near_forest o l d r g x B h₀
  apply direct_descends
  refine FramedOver.of_special y.c q (closedPoint K)
    (by rw [origin_closed];exact specializes_closedPoint) B ?_
  intro z
  rcases EPI.FastChain.Descent.fibre_shape u.model y.over q z with H|⟨p,hp⟩
  · refine frame_near_fibre y.c B (k z) U ?_ e
    intro w s
    obtain ⟨v,j,a⟩ := H w s
    exact i w (u.on_forest v j a)
  exact frame_near_singleton y.c B (k z) _ hp
end

section
/-! I, §7.2. The actual scalar and determinant have coarse residual lines for the same graphs. -/
open ProjCoordinates (space ground)
variable {x : MarkedFamily A a h}
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    {y : Contracted p (baseMap (swiftStrict V t) (diskMap V t))}
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsSeparated b] [IsClosedImmersion k]
    [IsLocallyNoetherian y.target]
variable {u : OriginalFrame x y ψ k b} {s₀ : OriginalNodes x y u} (G : Graphs s₀)

/-- The residual line on the coarse model remembers the exact line on
the original surface, with its given multidegree removed. -/
structure Factor (L : InvertibleSheaf (swiftStrict V t).subscheme) (m : Ten → ℤ) where
  coarse : LineBundleClass y.target
  value : LineBundleClass.pullback y.c coarse = G.remainder o l d r g L m

theorem Graphs.factors (q : IsPullback k b y.base (origin K)) (D : Div) :
    Nonempty (Factor o l d r g G (actualOriginalSwiftScalarBundle a t D) (oldClass D).2) ∧
    Nonempty (Factor o l d r g G (actual_swift_model_conormal a h) (fun _ => 1)) := by
  obtain ⟨a,b⟩ := G.both_on_forest o l d r g D
  obtain ⟨F,e⟩ := u.descends o l d r g q _ a
  obtain ⟨H,w⟩ := u.descends o l d r g q _ b
  exact ⟨⟨⟨F,e⟩⟩,⟨⟨H,w⟩⟩⟩
end

section
/-! I, §7.2. Read back the original classes and their restrictions on the normalization and generic fibre. -/
variable {o l d r g}
open ProjCoordinates (space ground)
variable {x : MarkedFamily A a h}
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    {y : Contracted p (baseMap (swiftStrict V t) (diskMap V t))}
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsSeparated b] [IsClosedImmersion k]
    [IsLocallyNoetherian y.target]
variable {u : OriginalFrame x y ψ k b} {s₀ : OriginalNodes x y u} {G : Graphs s₀}
variable {L : InvertibleSheaf (swiftStrict V t).subscheme} {m : Ten → ℤ}
    (F : Factor o l d r g G L m)

theorem Factor.recover :
    LineBundleClass.mk L = LineBundleClass.pullback y.c F.coarse *
      correction (G.divisor o l d r g) (vertexValue m ∘ atSlot) := by
  rw [F.value,Graphs.remainder,residual,mul_assoc]
  have h : correction (G.divisor o l d r g) (fun z => - (vertexValue m ∘ atSlot) z) =
      (correction (G.divisor o l d r g) (vertexValue m ∘ atSlot))⁻¹ := by
    simp only [correction,zpow_neg,Finset.prod_inv_distrib]
  rw [h,inv_mul_cancel,mul_one]

theorem Factor.root :
    LineBundleClass.pullback u.D.ν (LineBundleClass.pullback k F.coarse) =
      LineBundleClass.mk (lineOn (u.C.line lineV) L) := by
  rw [LineBundleClass.pullback_comp,← u.model.root,← LineBundleClass.pullback_comp,F.value]
  exact G.remainder_root o l d r g L m

theorem Factor.restrict {C : Scheme.{u}} (i : C ⟶ (swiftStrict V t).subscheme) :
    LineBundleClass.mk (lineOn i L) =
      LineBundleClass.pullback (i ≫ y.c) F.coarse *
        correction (fun z => LineBundleClass.pullback i (G.divisor o l d r g z))
          (vertexValue m ∘ atSlot) := by
  rw [lineOn,← pullback_mk,F.recover,LineBundleClass.pullback_mul,
    LineBundleClass.pullback_comp,correction_pull]
end

section
/-! I, §7.2. The readbacks are the original scalar line and the conormal bundle on the fixed geometric generic curve. -/
variable {o l d r g}
open ProjCoordinates (space ground)
variable {x : MarkedFamily A a h}
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    {y : Contracted p (baseMap (swiftStrict V t) (diskMap V t))}
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsSeparated b] [IsClosedImmersion k]
    [IsLocallyNoetherian y.target]
variable {u : OriginalFrame x y ψ k b} {s₀ : OriginalNodes x y u} {G : Graphs s₀}


theorem scalar_readback {D : Div} (d₀ : Nonnegative D)
    (F : Factor o l d r g G (actualOriginalSwiftScalarBundle a t D) (oldClass D).2) :
    LineBundleClass.mk (A.fastOn D) =
      LineBundleClass.pullback (x.q ≫ y.c) F.coarse *
        correction (fun z => LineBundleClass.pullback x.q (G.divisor o l d r g z))
          (vertexValue (oldClass D).2 ∘ atSlot) := by
  apply Eq.trans _ (F.restrict x.q)
  rw [lineOn,mk_eq_mk_iff,InvertibleSheaf.pullback_obj_obj]
  exact ⟨(x.line D d₀).symm⟩

theorem determinant_readback
    (F : Factor o l d r g G (actual_swift_model_conormal a h) (fun _ => 1)) :
    LineBundleClass.mk (conormalBundle A.C.cartier) =
      LineBundleClass.pullback (x.q ≫ y.c) F.coarse *
        correction (fun z => LineBundleClass.pullback x.q (G.divisor o l d r g z))
          (vertexValue (fun _ => 1) ∘ atSlot) := by
  apply Eq.trans _ (F.restrict x.q)
  rw [lineOn,mk_eq_mk_iff,InvertibleSheaf.pullback_obj_obj]
  exact ⟨x.det.symm⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
