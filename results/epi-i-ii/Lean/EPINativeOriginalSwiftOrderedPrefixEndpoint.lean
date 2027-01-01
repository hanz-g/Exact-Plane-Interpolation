import EPINativeOriginalSwiftOrderedPrefixSeam
import EPIPaperIEulerGround
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! Factor the literal original labelled point of each true 16/6
prefix intersection into its actual next component. The endpoint
ground section and the seam inclusion are the canonical original
arrows required by the native rational-chain cohomology peel. -/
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

open EPI.Incidence.Coble.Thickness (diskMap)

private theorem actual_swift_original_label_endpoint
    (I J : (AlphaActualSecond V t).IdealSheafData)
    (α : Marked.Label) (hEq : I ⊔ J = (swiftPoint a h α).ker) :
    ∃ s : SpecOf K ⟶ J.subscheme,
      s ≫ J.subschemeι = swiftPoint a h α ∧
      s ≫ (J.subschemeι ≫ (diskMap V t ≫ CurveEuler.fieldMap K)) = 𝟙 _ ∧
      ∃ e : (I ⊔ J).subscheme ≅ s.ker.subscheme,
        e.hom ≫ s.ker.subschemeι =
          Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right) := by
  let x := swiftPoint a h α
  have hle : J ≤ x.ker := le_sup_right.trans hEq.le
  let s := IsClosedImmersion.lift J.subschemeι x (J.ker_subschemeι.trans_le hle)
  have hs : s ≫ J.subschemeι = x := IsClosedImmersion.lift_fac _ _ _
  have hg : seam a h ≫ (diskMap V t ≫ CurveEuler.fieldMap K) = OldNodes.ground V := by
    rw [ModifiedCentre.seam, Category.assoc]
    exact congrArg (fun m => (FiberEquation.center V).subschemeι ≫ m)
      (CurveEuler.old_ground a h)
  have hx : x ≫ (diskMap V t ≫ CurveEuler.fieldMap K) = 𝟙 _ := by
    change (OldNodes.fast V h.apart α ≫ seam a h) ≫
      (diskMap V t ≫ CurveEuler.fieldMap K) = _
    rw [Category.assoc, hg]
    exact (OldNodes.fast_cut V h.apart).ground α
  have hS : s.ker = (I ⊔ J).comap J.subschemeι := by
    calc
      _ = (s ≫ J.subschemeι).ker.comap J.subschemeι :=
        (Scheme.Hom.comap_ker_comp_of_isClosedImmersion s J.subschemeι).symm
      _ = _ := by rw [hs, hEq]
  let v := Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right)
  have hv : v.ker = s.ker :=
    (ker_inclusion (show J ≤ I ⊔ J from le_sup_right)).trans hS.symm
  have hker : s.ker.subschemeι.ker = v.ker := s.ker.ker_subschemeι.trans hv.symm
  let f := IsClosedImmersion.lift s.ker.subschemeι v hker.le
  let : IsIso f := IsClosedImmersion.isIso_lift _ _ hker
  refine ⟨s, hs, ?_, asIso f, ?_⟩
  · rw [← Category.assoc, hs, hx]
  exact IsClosedImmersion.lift_fac _ _ _

theorem actual_swift_long_ordered_prefix_endpoint
    (o : Old a h) (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (order : ℕ → Fin 16) (n k : ℕ) (hk : k ≤ n)
    (hPositive : ∀ i ≤ n+1, 0 < (order i).val)
    (hAdjacent : (order k).val + 1 = (order (n+1)).val ∨
      (order (n+1)).val + 1 = (order k).val)
    (hFurther : ∀ i ≤ n, i ≠ k → (order i).val + 1 < (order (n+1)).val ∨
      (order (n+1)).val + 1 < (order i).val) :
    let I := actualSwiftLongPrefix a h ψ order n
    let J := actualSwiftVertexIdeal a h ψ (longVertices (order (n+1)))
    ∃ q : SpecOf K ⟶ J.subscheme,
      q ≫ J.subschemeι = swiftPoint a h
        (if (order k).val < (order (n+1)).val then
          longWalk (order k) else longWalk (order (n+1))) ∧
      q ≫ (J.subschemeι ≫ (diskMap V t ≫ CurveEuler.fieldMap K)) = 𝟙 _ ∧
      ∃ e : (I ⊔ J).subscheme ≅ q.ker.subscheme,
        e.hom ≫ q.ker.subschemeι =
          Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right) := by
  intro I J
  exact actual_swift_original_label_endpoint I J _
    (actual_swift_long_ordered_prefix_seam o s l order n k hk hPositive hAdjacent hFurther)

theorem actual_swift_short_ordered_prefix_endpoint
    (o : Old a h) (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (order : ℕ → Fin 6) (n k : ℕ) (hk : k ≤ n)
    (hPositive : ∀ i ≤ n+1, 0 < (order i).val)
    (hAdjacent : (order k).val + 1 = (order (n+1)).val ∨
      (order (n+1)).val + 1 = (order k).val)
    (hFurther : ∀ i ≤ n, i ≠ k → (order i).val + 1 < (order (n+1)).val ∨
      (order (n+1)).val + 1 < (order i).val) :
    let I := actualSwiftShortPrefix a h ψ order n
    let J := actualSwiftVertexIdeal a h ψ (shortVertices (order (n+1)))
    ∃ q : SpecOf K ⟶ J.subscheme,
      q ≫ J.subschemeι = swiftPoint a h
        (if (order k).val < (order (n+1)).val then
          shortWalk (order k) else shortWalk (order (n+1))) ∧
      q ≫ (J.subschemeι ≫ (diskMap V t ≫ CurveEuler.fieldMap K)) = 𝟙 _ ∧
      ∃ e : (I ⊔ J).subscheme ≅ q.ker.subscheme,
        e.hom ≫ q.ker.subschemeι =
          Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right) := by
  intro I J
  exact actual_swift_original_label_endpoint I J _
    (actual_swift_short_ordered_prefix_seam o s l order n k hk hPositive hAdjacent hFurther)

end
end EPI.Incidence.Coble.RulingPoint
