import EPIPaperICommonFastModelSignedCorrections

/-! I, §7.2. Joint neutralization on the twenty actual exceptional components. -/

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
/-! I, §7.2. Index the internal components with their graph positions. -/
open EPI.FastChain.Thickness (longRoute shortRoute)
open EPI.FastChain.Descent (internal_routes)

/-- Indices of the horizontal graphs. They coincide with the indices
of the internal components, so no graph is used twice. -/
abbrev Slot := Fin 15 ⊕ Fin 5

def atSlot : Slot → Vertex
  | .inl i => longRoute.v (i.val + 1)
  | .inr i => shortRoute.v (i.val + 1)

theorem atSlot_ne (s : Slot) : atSlot s ≠ lineV := by
  cases s with
  | inl i => exact longRoute.internal _ (by omega) i.isLt
  | inr i => exact shortRoute.internal _ (by omega) i.isLt

open scoped Fin.CommRing in
theorem atSlot_injective : Function.Injective atSlot := by
  have a (i : Fin 15) : atSlot (.inl i) = longVertices i.succ := by
    change longVertices (Nat.cast (i.val+1)) = _
    rw [show i.val+1 = i.succ.val from rfl,Fin.cast_val_eq_self]
  have b (i : Fin 5) : atSlot (.inr i) = shortVertices i.succ := by
    change shortVertices (Nat.cast (i.val+1)) = _
    rw [show i.val+1 = i.succ.val from rfl,Fin.cast_val_eq_self]
  have c (i : Fin 15) (j : Fin 5) : atSlot (.inl i) ≠ atSlot (.inr j) := by
    rw [a,b]
    exact fun h => (Fin.succ_ne_zero i) ((vertices_simple.2.2 _ _).mp h).1
  rintro (i|i) (j|j) e
  · rw [a,a] at e
    exact congrArg Sum.inl (Fin.succ_injective _ (vertices_simple.1 e))
  · exact (c i j e).elim
  · exact (c j i e.symm).elim
  rw [b,b] at e
  exact congrArg Sum.inr (Fin.succ_injective _ (vertices_simple.2.1 e))

theorem atSlot_cover (v : Vertex) (e : v ≠ lineV) : ∃ s : Slot, v = atSlot s := by
  rcases internal_routes v e with ⟨j,h,l,rfl⟩|⟨j,h,l,rfl⟩
  · exact ⟨.inl ⟨j-1,by omega⟩,congrArg longRoute.v (show j = j-1+1 from by omega)⟩
  exact ⟨.inr ⟨j-1,by omega⟩,congrArg shortRoute.v (show j = j-1+1 from by omega)⟩
end

section
/-! I, §7.2. One horizontal Cartier divisor per internal component, on the original model. -/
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

def Graphs.sec : Slot → (SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme) :=
  Sum.elim (fun i => (G.long (i.val+1) (Nat.succ_pos _) i.isLt).σ)
    (fun i => (G.short (i.val+1) (Nat.succ_pos _) i.isLt).σ)

theorem Graphs.sec_base (s : Slot) :
    G.sec s ≫ baseMap (swiftStrict V t) (diskMap V t) = 𝟙 _ := by
  cases s with
  | inl i => exact (G.long _ (Nat.succ_pos _) i.isLt).base
  | inr i => exact (G.short _ (Nat.succ_pos _) i.isLt).base

include o l d r g in
theorem Graphs.sec_cartier (s : Slot) : (G.sec s).ker.IsEffectiveCartier := by
  cases s with
  | inl i =>
    exact PathGraph.cartier o l d r g (G.long _ (Nat.succ_pos _) i.isLt) (Nat.succ_pos _) i.isLt
  | inr i =>
    exact PathGraph.cartier o l d r g (G.short _ (Nat.succ_pos _) i.isLt) (Nat.succ_pos _) i.isLt

theorem Graphs.sec_support (s : Slot) (v : Vertex) :
    (origin K ≫ G.sec s ≫ (swiftStrict V t).subschemeι) (closedPoint K) ∈
      (actualSwiftVertexIdeal a h ψ v).support ↔ v = atSlot s := by
  cases s with
  | inl i => exact (G.long _ (Nat.succ_pos _) i.isLt).support v
  | inr i => exact (G.short _ (Nat.succ_pos _) i.isLt).support v

def Graphs.divisor (s : Slot) : LineBundleClass (swiftStrict V t).subscheme :=
  LineBundleClass.mk (withPole (G.sec_cartier o l d r g s))
end

section
/-! I, §7.2. The actual horizontal classes give the identity matrix on the internal curves. -/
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

theorem Graphs.divisor_misses (s : Slot) {v : Vertex} (w : v ≠ atSlot s)
    {C : Scheme.{u}} (i : C ⟶ (swiftStrict V t).subscheme) [IsClosedImmersion i]
    (e : (i ≫ (swiftStrict V t).subschemeι).ker = actualSwiftVertexIdeal a h ψ v) :
    LineBundleClass.pullback i (G.divisor o l d r g s) = 1 := by
  have := x.smoothing.family.proper
  rw [divisor,pullback_mk]
  apply (class_of_miss (i:=(swiftStrict V t).subschemeι) (G.sec_base s)
    (G.sec_cartier o l d r g s) i _).2
  rw [e]
  exact mt (G.sec_support s v).mp w

theorem Graphs.divisor_unit (s : Slot) :
    let J := actualSwiftVertexIdeal a h ψ (atSlot s)
    let _ : J.subscheme.Over (SpecOf K) := ⟨J.subschemeι ≫ diskMap V t ≫ CurveEuler.fieldMap K⟩
    ∀ i : J.subscheme ⟶ (swiftStrict V t).subscheme, IsClosedImmersion i →
      i ≫ (swiftStrict V t).subschemeι = J.subschemeι →
      eulerDegree K (LineBundleClass.pullback i (G.divisor o l d r g s)) = 1 := by
  intro J _ i ci e
  have H := internal_line o l d r g (atSlot s) (atSlot_ne s)
  rw [divisor,pullback_mk,eulerDegree_mk]
  revert e ci i
  cases s with
  | inl i =>
    intro j cj e
    exact (PathGraph.degree g (G.long _ (Nat.succ_pos _) i.isLt)
      (G.sec_cartier o l d r g (.inl i)) _ H j cj e).trans (ite_eq_left rfl)
  | inr i =>
    intro j cj e
    exact (PathGraph.degree g (G.short _ (Nat.succ_pos _) i.isLt)
      (G.sec_cartier o l d r g (.inr i)) _ H j cj e).trans (ite_eq_left rfl)
end

section
/-! I, §7.2. Subtract the measured multidegree on the original model. -/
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

def Graphs.remainder (T : InvertibleSheaf (swiftStrict V t).subscheme) (m : Ten → ℤ) :
    LineBundleClass (swiftStrict V t).subscheme :=
  residual (LineBundleClass.mk T) (G.divisor o l d r g) (vertexValue m ∘ atSlot)

theorem Graphs.remainder_root (T : InvertibleSheaf (swiftStrict V t).subscheme) (m : Ten → ℤ) :
    LineBundleClass.pullback (u.C.line lineV) (G.remainder o l d r g T m) =
      LineBundleClass.mk (lineOn (u.C.line lineV) T) := by
  have := u.C.closed lineV
  rw [remainder,residual_away,pullback_mk]
  · rfl
  intro s
  exact G.divisor_misses o l d r g s (atSlot_ne s).symm _ (u.images _)

theorem Graphs.remove_degree (T : InvertibleSheaf (swiftStrict V t).subscheme) (m : Ten → ℤ)
    (v : Vertex) (w : v ≠ lineV) :
    let J := actualSwiftVertexIdeal a h ψ v
    let _ : J.subscheme.Over (SpecOf K) := ⟨J.subschemeι ≫ diskMap V t ≫ CurveEuler.fieldMap K⟩
    ∀ i : J.subscheme ⟶ (swiftStrict V t).subscheme, IsClosedImmersion i →
      i ≫ (swiftStrict V t).subschemeι = J.subschemeι →
      (lineOn i T).eulerDegree K = vertexValue m v →
      LineBundleClass.pullback i (G.remainder o l d r g T m) = 1 := by
  obtain ⟨s,rfl⟩ := atSlot_cover v w
  intro J overJ i ci e hT
  obtain ⟨E,hE⟩ := internal_line o l d r g _ w
  apply residual_on_line (K:=K) E hE _ _ _ i s _ (G.divisor_unit o l d r g s i ci e)
  · rw [pullback_mk,eulerDegree_mk]
    exact hT
  intro j ne
  exact G.divisor_misses o l d r g j (atSlot_injective.ne ne.symm) i (by rw [e,ker_subschemeι])
end

section
/-! I, §7.2. Remove the actual scalar and determinant multidegrees simultaneously. -/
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

/-- Triviality after removing the measured degrees is intrinsic to the
component. In particular it can be read in any of the contracted model's
chosen parametrizations. -/
def InnerUnit (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t))
    (T : LineBundleClass (swiftStrict V t).subscheme) : Prop :=
  ∀ v : Vertex, v ≠ lineV → ∀ {C : Scheme.{u}} (i : C ⟶ (swiftStrict V t).subscheme),
    (i ≫ (swiftStrict V t).subschemeι).ker = actualSwiftVertexIdeal a h ψ v →
    LineBundleClass.pullback i T = 1

theorem Graphs.neutralize (D : Div) :
    InnerUnit a h ψ (G.remainder o l d r g (actualOriginalSwiftScalarBundle a t D)
        (oldClass D).2) ∧
    InnerUnit a h ψ (G.remainder o l d r g (actual_swift_model_conormal a h)
        (fun _ => 1)) := by
  suffices H : ∀ w : Vertex, w ≠ lineV → ∀ {C : Scheme.{u}} (i : C ⟶ (swiftStrict V t).subscheme),
      (i ≫ (swiftStrict V t).subschemeι).ker = actualSwiftVertexIdeal a h ψ w →
      (LineBundleClass.pullback i (G.remainder o l d r g (actualOriginalSwiftScalarBundle a t D)
          (oldClass D).2) = 1 ∧
       LineBundleClass.pullback i (G.remainder o l d r g (actual_swift_model_conormal a h)
          (fun _ => 1)) = 1) from
    ⟨fun v w _ i e => (H v w i e).1,fun v w _ i e => (H v w i e).2⟩
  intro v w C i ei
  obtain ⟨j,ej,cj,hj⟩ := total_degrees o l d r g D v w
  let z := (swiftStrict V t).subschemeι
  have k : j.ker ≤ i.ker := by
    rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion j z,
        ← Scheme.Hom.comap_ker_comp_of_isClosedImmersion i z,
        show j ≫ z = _ from ej,ker_subschemeι,show (i ≫ z).ker = _ from ei]
  have e₁ := G.remove_degree o l d r g (actualOriginalSwiftScalarBundle a t D)
    (oldClass D).2 v w j cj ej (Prod.mk.inj hj).1
  have e₂ := G.remove_degree o l d r g (actual_swift_model_conormal a h)
    (fun _ => 1) v w j cj ej (Prod.mk.inj hj).2
  rw [← IsClosedImmersion.lift_fac j i k,← LineBundleClass.pullback_comp,
    ← LineBundleClass.pullback_comp,e₁,e₂,LineBundleClass.pullback_one]
  exact ⟨rfl,rfl⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
