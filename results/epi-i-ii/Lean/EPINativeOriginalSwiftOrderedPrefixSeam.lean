import EPINativeOriginalSwiftVertexIdealGraph
import EPINativeOriginalSwiftInternalChainNoChord
import EPINativeRationalChainHOne

/-! On the actual original long/short internal circuits, a new
component with the numerically specified single prior neighbor meets
the entire already accumulated *native ideal meet* in that precise
original marked point. The order may start at any internal component
and grow at either end (for the possible unique negative-degree term). -/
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
open EPI.NativeRationalChainHOne (nativeRationalChainMeet)

private theorem native_sup_inf_eq_sup_right_of_left_coprime {X : Scheme.{u}}
    (B P Q : X.IdealSheafData) (h : B ⊔ P = ⊤) :
    B ⊔ (P ⊓ Q) = B ⊔ Q := by
  apply Scheme.IdealSheafData.ext
  funext U
  have hU : B.ideal U ⊔ P.ideal U = ⊤ := by
    have he := congrArg (fun D : X.IdealSheafData ↦ D.ideal U) h
    simpa only [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply,
      Scheme.IdealSheafData.ideal_top, Pi.top_apply] using he
  change B.ideal U ⊔ (P.ideal U ⊓ Q.ideal U) = B.ideal U ⊔ Q.ideal U
  refine le_antisymm (sup_le_sup_left inf_le_right _) ?_
  exact (Ideal.sup_mul_eq_of_coprime_left (K:=Q.ideal U) hU).ge.trans
    (sup_le_sup_left Ideal.mul_le_inf _)

private theorem native_prefix_comax {X : Scheme.{u}} (C : ℕ → X.IdealSheafData)
    (B : X.IdealSheafData) (n : ℕ) (h : ∀ i ≤ n, B ⊔ C i = ⊤) :
    B ⊔ nativeRationalChainMeet (C 0) (fun i ↦ C (i+1)) n = ⊤ := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have hP := ih (fun i hi ↦ h i (Nat.le_succ_of_le hi))
    change B ⊔ (nativeRationalChainMeet (C 0) (fun i ↦ C (i+1)) n ⊓ C (n+1)) = _
    exact (native_sup_inf_eq_sup_right_of_left_coprime _ _ _ hP).trans (h (n+1) le_rfl)

private theorem native_prefix_sup_eq_at {X : Scheme.{u}} (C : ℕ → X.IdealSheafData)
    (B : X.IdealSheafData) (n k : ℕ) (hk : k ≤ n)
    (h : ∀ i ≤ n, i ≠ k → B ⊔ C i = ⊤) :
    B ⊔ nativeRationalChainMeet (C 0) (fun i ↦ C (i+1)) n = B ⊔ C k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    rfl
  | succ n ih =>
    change B ⊔ (nativeRationalChainMeet (C 0) (fun i ↦ C (i+1)) n ⊓ C (n+1)) = _
    by_cases he : k = n+1
    · subst k
      have hP := native_prefix_comax C B n (fun i hi ↦ h i (Nat.le_succ_of_le hi) (by omega))
      exact native_sup_inf_eq_sup_right_of_left_coprime _ _ _ hP
    · have hk' : k ≤ n := by omega
      have hP := ih k hk' (fun i hi hne ↦ h i (Nat.le_succ_of_le hi) hne)
      have hC : B ⊔ C (n+1) = ⊤ := h (n+1) le_rfl (Ne.symm he)
      calc
        _ = B ⊔ (C (n+1) ⊓ nativeRationalChainMeet (C 0) (fun i ↦ C (i+1)) n) := by rw [inf_comm]
        _ = _ := (native_sup_inf_eq_sup_right_of_left_coprime _ _ _ hC).trans hP

def actualSwiftLongPrefix (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t))
    (order : ℕ → Fin 16) (n : ℕ) : (AlphaActualSecond V t).IdealSheafData :=
  nativeRationalChainMeet (actualSwiftVertexIdeal a h ψ (longVertices (order 0)))
    (fun i ↦ actualSwiftVertexIdeal a h ψ (longVertices (order (i+1)))) n

theorem actual_swift_long_ordered_prefix_seam
    (o : Old a h) (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (order : ℕ → Fin 16) (n k : ℕ) (hk : k ≤ n)
    (hPositive : ∀ i ≤ n+1, 0 < (order i).val)
    (hAdjacent : (order k).val + 1 = (order (n+1)).val ∨
      (order (n+1)).val + 1 = (order k).val)
    (hFurther : ∀ i ≤ n, i ≠ k → (order i).val + 1 < (order (n+1)).val ∨
      (order (n+1)).val + 1 < (order i).val) :
    actualSwiftLongPrefix a h ψ order n ⊔
        actualSwiftVertexIdeal a h ψ (longVertices (order (n+1))) =
      (swiftPoint a h (if (order k).val < (order (n+1)).val then
        longWalk (order k) else longWalk (order (n+1)))).ker := by
  let C : ℕ → (AlphaActualSecond V t).IdealSheafData :=
    fun i ↦ actualSwiftVertexIdeal a h ψ (longVertices (order i))
  have hOff (i : ℕ) (hi : i ≤ n) (hne : i ≠ k) : C (n+1) ⊔ C i = ⊤ := by
    have hg := hFurther i hi hne
    have hne' : longVertices (order (n+1)) ≠ longVertices (order i) := by
      intro hz
      have hv := congrArg Fin.val (vertices_simple.1 hz)
      rcases hg with hg|hg <;> omega
    have hNo : ¬ ∃ α : Marked.Label,
        FastContacts.joins α (longVertices (order (n+1))) (longVertices (order i)) := by
      rintro ⟨α,hα⟩
      rcases hg with hg|hg
      · apply actual_original_long_internal_no_chord (order i) (order (n+1)) (hPositive i (Nat.le_succ_of_le hi)) hg
        refine ⟨α,?_⟩
        rcases hα with hα|hα
        · exact .inr hα
        exact .inl hα
      · exact actual_original_long_internal_no_chord (order (n+1)) (order i) (hPositive _ le_rfl) hg ⟨α,hα⟩
    exact actual_swift_vertex_intersection_of_no_join o s l _ _ hne' hNo
  have he := native_prefix_sup_eq_at C (C (n+1)) n k hk hOff
  change nativeRationalChainMeet (C 0) (fun i ↦ C (i+1)) n ⊔ C (n+1) = _
  rw [sup_comm, he]
  rcases hAdjacent with hadj|hadj
  · have hnew : order (n+1) = order k + 1 := by
      apply Fin.ext
      have ht : (order k).val + (1 : Fin 16).val < 16 := by
        change (order k).val + 1 < 16
        have hlt := (order (n+1)).isLt
        omega
      rw [Fin.val_add_eq_of_add_lt ht]
      exact hadj.symm
    have hJ : FastContacts.joins (longWalk (order k))
        (longVertices (order k)) (longVertices (order (n+1))) := by
      rw [hnew]
      exact consecutive.1 _
    rw [ite_eq_left (show (order k).val < (order (n+1)).val by omega), sup_comm]
    exact actual_swift_vertex_intersection_of_join o s l _ _ _ hJ
  · have hk' : order k = order (n+1) + 1 := by
      apply Fin.ext
      have ht : (order (n+1)).val + (1 : Fin 16).val < 16 := by
        change (order (n+1)).val + 1 < 16
        have hlt := (order k).isLt
        omega
      rw [Fin.val_add_eq_of_add_lt ht]
      exact hadj.symm
    have hJ : FastContacts.joins (longWalk (order (n+1)))
        (longVertices (order (n+1))) (longVertices (order k)) := by
      rw [hk']
      exact consecutive.1 _
    rw [ite_eq_right (show ¬ (order k).val < (order (n+1)).val by omega)]
    exact actual_swift_vertex_intersection_of_join o s l _ _ _ hJ

def actualSwiftShortPrefix (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t))
    (order : ℕ → Fin 6) (n : ℕ) : (AlphaActualSecond V t).IdealSheafData :=
  nativeRationalChainMeet (actualSwiftVertexIdeal a h ψ (shortVertices (order 0)))
    (fun i ↦ actualSwiftVertexIdeal a h ψ (shortVertices (order (i+1)))) n

theorem actual_swift_short_ordered_prefix_seam
    (o : Old a h) (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (order : ℕ → Fin 6) (n k : ℕ) (hk : k ≤ n)
    (hPositive : ∀ i ≤ n+1, 0 < (order i).val)
    (hAdjacent : (order k).val + 1 = (order (n+1)).val ∨
      (order (n+1)).val + 1 = (order k).val)
    (hFurther : ∀ i ≤ n, i ≠ k → (order i).val + 1 < (order (n+1)).val ∨
      (order (n+1)).val + 1 < (order i).val) :
    actualSwiftShortPrefix a h ψ order n ⊔
        actualSwiftVertexIdeal a h ψ (shortVertices (order (n+1))) =
      (swiftPoint a h (if (order k).val < (order (n+1)).val then
        shortWalk (order k) else shortWalk (order (n+1)))).ker := by
  let C : ℕ → (AlphaActualSecond V t).IdealSheafData :=
    fun i ↦ actualSwiftVertexIdeal a h ψ (shortVertices (order i))
  have hOff (i : ℕ) (hi : i ≤ n) (hne : i ≠ k) : C (n+1) ⊔ C i = ⊤ := by
    have hg := hFurther i hi hne
    have hne' : shortVertices (order (n+1)) ≠ shortVertices (order i) := by
      intro hz
      have hv := congrArg Fin.val (vertices_simple.2.1 hz)
      rcases hg with hg|hg <;> omega
    have hNo : ¬ ∃ α : Marked.Label,
        FastContacts.joins α (shortVertices (order (n+1))) (shortVertices (order i)) := by
      rintro ⟨α,hα⟩
      rcases hg with hg|hg
      · apply actual_original_short_internal_no_chord (order i) (order (n+1)) (hPositive i (Nat.le_succ_of_le hi)) hg
        refine ⟨α,?_⟩
        rcases hα with hα|hα
        · exact .inr hα
        exact .inl hα
      · exact actual_original_short_internal_no_chord (order (n+1)) (order i) (hPositive _ le_rfl) hg ⟨α,hα⟩
    exact actual_swift_vertex_intersection_of_no_join o s l _ _ hne' hNo
  have he := native_prefix_sup_eq_at C (C (n+1)) n k hk hOff
  change nativeRationalChainMeet (C 0) (fun i ↦ C (i+1)) n ⊔ C (n+1) = _
  rw [sup_comm, he]
  rcases hAdjacent with hadj|hadj
  · have hnew : order (n+1) = order k + 1 := by
      apply Fin.ext
      have ht : (order k).val + (1 : Fin 6).val < 6 := by
        change (order k).val + 1 < 6
        have hlt := (order (n+1)).isLt
        omega
      rw [Fin.val_add_eq_of_add_lt ht]
      exact hadj.symm
    have hJ : FastContacts.joins (shortWalk (order k))
        (shortVertices (order k)) (shortVertices (order (n+1))) := by
      rw [hnew]
      exact consecutive.2 _
    rw [ite_eq_left (show (order k).val < (order (n+1)).val by omega), sup_comm]
    exact actual_swift_vertex_intersection_of_join o s l _ _ _ hJ
  · have hk' : order k = order (n+1) + 1 := by
      apply Fin.ext
      have ht : (order (n+1)).val + (1 : Fin 6).val < 6 := by
        change (order (n+1)).val + 1 < 6
        have hlt := (order k).isLt
        omega
      rw [Fin.val_add_eq_of_add_lt ht]
      exact hadj.symm
    have hJ : FastContacts.joins (shortWalk (order (n+1)))
        (shortVertices (order (n+1))) (shortVertices (order k)) := by
      rw [hk']
      exact consecutive.2 _
    rw [ite_eq_right (show ¬ (order k).val < (order (n+1)).val by omega)]
    exact actual_swift_vertex_intersection_of_join o s l _ _ _ hJ

end
end EPI.Incidence.Coble.RulingPoint
