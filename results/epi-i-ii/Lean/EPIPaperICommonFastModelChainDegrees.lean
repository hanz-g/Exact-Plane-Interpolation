import EPIPaperICommonFastModelVertexPair
import EPILoopSlotCoordinates

/-! I, §7.2. On both oriented loops the geometric multidegrees are exactly the original arrays, with bridges at the odd positions. -/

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

section
/-! I, §7.2. The odd positions of the two walks are exactly bridge slots for the degree arrays. -/
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
open FastContacts EPI.Mixed
open Finset

theorem bridge_slot (d : ℕ → ℤ) (n i : ℕ) : stretch n 2 d (2*i) = 0 := by
  apply sum_eq_zero
  intro j _
  rw [dot,ite_eq_right (by omega),mul_zero]

theorem old_slot (d : ℕ → ℤ) (n i : ℕ) (hi : i < n) : stretch n 2 d (2*i+1) = d i := by
  unfold stretch
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [dot,ite_eq_left (by omega),mul_one]
  intro j _ hj
  rw [dot,ite_eq_right (by omega),mul_zero]

theorem walking (m : Ten → ℤ) (x : Ten) :
    vertexValue m (.inl (EPI.Incidence.Coble.ordered x)) = m x :=
  congrArg m (OldNodes.position.apply_symm_apply x)

theorem bridge_places :
    (∀ i : Fin 8, ∃ j, longVertices ⟨2*i.val+1,by omega⟩ = .inr j) ∧
    ∀ i : Fin 3, ∃ j, shortVertices ⟨2*i.val+1,by omega⟩ = .inr j := by
  decide +kernel
end

section
/-! I, §7.2. Identify the genuine order of the 15 and 5 internal components with both arrays. -/
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
open FastContacts EPI.Mixed
open Finset

theorem on_long (m : Ten → ℤ) (i : ℕ) (hi : i < 15) :
    vertexValue m (longVertices ⟨i+1,by omega⟩) =
      bigLoop (m ∘ Slots.positions) i := by
  obtain ⟨k,rfl|rfl⟩ : ∃ k : ℕ, i = 2*k ∨ i = 2*k+1 := ⟨i/2,by omega⟩
  · obtain ⟨j,h⟩ := bridge_places.1 ⟨k,by omega⟩
    rw [h,bigLoop,bridge_slot]
    rfl
  · have h := Slots.walk.1 ⟨k,by omega⟩
    change longVertices ⟨2*(k+1),by omega⟩ = _ at h
    rw [show (⟨2*k+1+1,by omega⟩ : Fin 16) = ⟨2*(k+1),by omega⟩ by ext; dsimp;omega]
    rw [h,walking,bigLoop,old_slot _ _ _ (by omega)]
    exact congrArg (m ∘ Slots.positions)
      (show (⟨k+1,by omega⟩ : Ten) = ⟨(k+1)%10,Nat.mod_lt _ (by decide)⟩ from
        Fin.ext (Nat.mod_eq_of_lt (by omega : k+1<10)).symm)

theorem on_short (m : Ten → ℤ) (i : ℕ) (hi : i < 5) :
    vertexValue m (shortVertices ⟨i+1,by omega⟩) =
      smallLoop (m ∘ Slots.positions) i := by
  obtain ⟨k,rfl|rfl⟩ : ∃ k : ℕ, i = 2*k ∨ i = 2*k+1 := ⟨i/2,by omega⟩
  · obtain ⟨j,h⟩ := bridge_places.2 ⟨k,by omega⟩
    rw [h,smallLoop,bridge_slot]
    rfl
  · have h := Slots.walk.2 ⟨k,by omega⟩
    change shortVertices ⟨2*(k+1),by omega⟩ = _ at h
    rw [show (⟨2*k+1+1,by omega⟩ : Fin 6) = ⟨2*(k+1),by omega⟩ by ext; dsimp;omega]
    rw [h,walking,smallLoop,old_slot _ _ _ (by omega)]
    exact congrArg (m ∘ Slots.positions)
      (show (⟨k+8,by omega⟩ : Ten) = ⟨(k+8)%10,Nat.mod_lt _ (by decide)⟩ from
        Fin.ext (Nat.mod_eq_of_lt (by omega : k+8<10)).symm)
end

section
/-! I, §7.2. The two oriented walks in the original family carry the exact arrays used for the prescribed characters. -/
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

def Component (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t))
    (D : Div) (B : Vertex) (x y : ℤ) : Prop :=
    let J := actualSwiftVertexIdeal a h ψ B
    let _ : J.subscheme.Over (SpecOf K) :=
      ⟨J.subschemeι ≫ diskMap V t ≫ CurveEuler.fieldMap K⟩
    ∃ (u : J.subscheme ⟶ (swiftStrict V t).subscheme),
      u ≫ (swiftStrict V t).subschemeι = J.subschemeι ∧
      IsClosedImmersion u ∧
      (((InvertibleSheaf.pullback u).obj (actualOriginalSwiftScalarBundle a t D)).eulerDegree K,
        ((InvertibleSheaf.pullback u).obj (actual_swift_model_conormal a h)).eulerDegree K) =
      (x,y)

include o l d r g in
theorem chain_degrees (D : Div) :
    (∀ i : ℕ, ∀ h₁ : i < 15, Component a h ψ D (longVertices ⟨i+1,by omega⟩)
      (bigLoop ((oldClass D).2 ∘ Slots.positions) i) (bigLoop (fun _ => 1) i)) ∧
    ∀ i : ℕ, ∀ h₂ : i < 5, Component a h ψ D (shortVertices ⟨i+1,by omega⟩)
      (smallLoop ((oldClass D).2 ∘ Slots.positions) i) (smallLoop (fun _ => 1) i) := by
  constructor
  · intro i hi
    erw [← on_long (oldClass D).2 i hi,← on_long (fun _ => 1) i hi]
    have u : (⟨i+1,by omega⟩ : Fin 16) ≠ 0 := Fin.ne_of_val_ne (by simp)
    exact total_degrees o l d r g D _ (vertices_simple.1.ne u)
  intro i hi
  erw [← on_short (oldClass D).2 i hi,← on_short (fun _ => 1) i hi]
  have u : (⟨i+1,by omega⟩ : Fin 6) ≠ 0 := Fin.ne_of_val_ne (by simp)
  exact total_degrees o l d r g D _ (vertices_simple.2.1.ne u)
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
