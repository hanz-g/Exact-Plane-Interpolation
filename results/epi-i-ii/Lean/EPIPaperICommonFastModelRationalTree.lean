import EPIPaperICommonFastModelContractingLine
import EPINativeOriginalSwiftInternalChainConormalHOne

/-! I, §7.1. An elementary H¹ calculation for a tree constructed by schematic junctions. -/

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
/-! I, §7.1. Removing one rational end at a time gives H¹(O) = 0 on the actual schematic tree. -/
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open EPI.NativeRationalChainPeel (actual_native_rational_end_peel_HOne)
open EPI.NativeRationalChainHOne (nativeRationalChainMeet)
variable {X : Scheme.{u}} [X.Over (Spec (.of K))]

/-- Attaching along one rational point, with the equality of closed subschemes
needed for cohomology. -/
def Junction (K : Type u) [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (I J : Y.IdealSheafData) : Prop :=
  ∃ q : Spec (.of K) ⟶ J.subscheme, q ≫ J.subschemeι ≫ (Y ↘ Spec (.of K)) = 𝟙 _ ∧
    ∃ e : (I ⊔ J).subscheme ≅ q.ker.subscheme,
      e.hom ≫ q.ker.subschemeι = inclusion (show J ≤ I ⊔ J from le_sup_right)

def RationalLine (K : Type u) [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (J : Y.IdealSheafData) : Prop :=
  ∃ E : J.subscheme ≅ projectiveLine K,
    E.hom ≫ projectiveLine K ↘ Spec (.of K) = J.subschemeι ≫ Y ↘ Spec (.of K)

inductive Tree (K : Type u) [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))] :
    Y.IdealSheafData → Prop where
  | first {J} (line : RationalLine K J) : Tree K J
  | grow {I J} (base : Tree K I) (line : RationalLine K J)
      (meet : Junction K I J) : Tree K (I ⊓ J)

theorem cohomology_one_transfer {Y : Scheme.{u}} {M N : Y.Modules}
    (e : M ≅ N) (h : Subsingleton (Cohomology N 1)) : Subsingleton (Cohomology M 1) :=
  let k : Cohomology M 1 ≃+ Cohomology N 1 :=
    ((Scheme.Modules.cohomologyFunctor Y 1).mapIso e).addCommGroupIsoToAddEquiv
  k.injective.subsingleton

theorem on_rational_component (J : X.IdealSheafData) (c : RationalLine K J) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback J.subschemeι).obj
      (InvertibleSheaf.trivial X).obj) 1) ∧
    ∀ I, Junction K I J →
      Subsingleton (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj
        (InvertibleSheaf.trivial X).obj) 1) →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (I ⊓ J).subschemeι).obj
        (InvertibleSheaf.trivial X).obj) 1) := by
  let : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ X ↘ Spec (.of K)⟩
  obtain ⟨E,hE⟩ := c
  change E.hom ≫ projectiveLine K ↘ Spec (.of K) = J.subscheme ↘ Spec (.of K) at hE
  let : E.hom.IsOver (Spec (.of K)) := (Scheme.Hom.isOver_iff _).mpr hE
  let : IsProper (J.subscheme ↘ Spec (.of K)) := by rw [← hE];infer_instance
  let : SmoothOfRelativeDimension 1 (J.subscheme ↘ Spec (.of K)) :=
    E.smoothOfRelativeDimension_one_of_projectiveLine
  let : GeometricallyConnected (J.subscheme ↘ Spec (.of K)) :=
    E.geometricallyConnected_of_projectiveLine
  have v : CurveEuler.Value K (CurveEuler.O J.subscheme) 1 1 :=
    (CurveEuler.reference K).move E.inv (by
      rw [← hE, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
  let : Subsingleton (Cohomology (InvertibleSheaf.trivial J.subscheme).obj 1) := v.vanish 1 le_rfl
  refine ⟨cohomology_one_transfer (InvertibleSheaf.pullbackTrivialObjIso _) this,?_⟩
  rintro I ⟨q,hq,e,he⟩ old
  refine actual_native_rational_end_peel_HOne K I J (InvertibleSheaf.trivial X)
    Module.finrank_zero_of_subsingleton q hq e he old ?_
  rw [← eulerDegree_mk,← LineBundleClass.pullback_mk,mk_trivial,
    LineBundleClass.pullback_one,eulerDegree_one]

theorem Tree.h_one {J : X.IdealSheafData} (t : Tree K J) :
    Subsingleton (Cohomology (InvertibleSheaf.trivial J.subscheme).obj 1) := by
  apply cohomology_one_transfer (InvertibleSheaf.pullbackTrivialObjIso J.subschemeι).symm
  induction t with
  | first h => exact (on_rational_component _ h).1
  | grow _ h w ih => exact (on_rational_component _ h).2 _ w ih
end

section
/-! I, §7.1. A union of lines meeting the previous path in exactly one reduced point is a tree. -/
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open EPI.NativeRationalChainPeel (actual_native_rational_end_peel_HOne)
open EPI.NativeRationalChainHOne (nativeRationalChainMeet)
variable {X : Scheme.{u}} [X.Over (Spec (.of K))]

def path (f : ℕ → X.IdealSheafData) (n : ℕ) :=
  nativeRationalChainMeet (f 0) (fun i => f (i+1)) n

omit [X.Over (Spec (.of K))] in
theorem le_path {I : X.IdealSheafData} {f : ℕ → X.IdealSheafData} {n : ℕ} :
    I ≤ path f n ↔ ∀ i ≤ n, I ≤ f i := by
  induction n with
  | zero => simp [path,nativeRationalChainMeet]
  | succ n ih =>
    rw [show path f (n+1) = path f n ⊓ f (n+1) from rfl,le_inf_iff,ih]
    exact ⟨fun ⟨p,q⟩ i h => if r : i = n+1 then r.symm ▸ q else p i (by omega),
      fun p => ⟨fun i h => p i (by omega),p _ le_rfl⟩⟩

theorem of_path (f : ℕ → X.IdealSheafData) (n : ℕ)
    (r : ∀ i ≤ n, RationalLine K (f i))
    (v : ∀ i < n, Junction K (path f i) (f (i+1))) : Tree K (path f n) := by
  induction n with
  | zero => exact .first (r 0 le_rfl)
  | succ n ih =>
    exact .grow (ih (fun i h => r i (by omega)) (fun i h => v i (by omega)))
      (r _ le_rfl) (v n (by omega))
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
