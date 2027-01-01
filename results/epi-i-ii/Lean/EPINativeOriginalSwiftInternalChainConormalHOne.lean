import EPINativeOriginalSwiftInternalVertexConormalProfile
import EPINativeOriginalSwiftOrderedPrefixEndpoint
import EPINativeRationalChainPeel

/-! On the original fast modified family the two internal paths are
the literal 15- and 5-vertex closed unions obtained by omitting
the common central line. The actual strict-conormal line has degree
one on every old exceptional vertex and zero on every bridge.
Each induction step uses its original marked schematic seam, so
the H¹ vanishing is on the actual pulled line on that closed union. -/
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

open EPI.NativeRationalChainPeel (actual_native_rational_end_peel_HOne)
open EPI.NativeRationalChainHOne (nativeRationalChainMeet)

def actualSwiftLongInternalOrder (i : ℕ) : Fin 16 :=
  ⟨min (i+1) 15, by omega⟩

def actualSwiftShortInternalOrder (i : ℕ) : Fin 6 :=
  ⟨min (i+1) 5, by omega⟩

private theorem actual_long_internal_order_val (i : ℕ) (hi : i ≤ 14) :
    (actualSwiftLongInternalOrder i).val = i+1 := by
  change min (i+1) 15 = i+1
  omega

private theorem actual_short_internal_order_val (i : ℕ) (hi : i ≤ 4) :
    (actualSwiftShortInternalOrder i).val = i+1 := by
  change min (i+1) 5 = i+1
  omega

private theorem actual_long_vertex_ne_line (j : Fin 16) (hj : 0 < j.val) :
    longVertices j ≠ lineV := by
  intro h'
  have he : j = 0 := vertices_simple.1 (show longVertices j = longVertices 0 from h')
  have hv := congrArg Fin.val he
  change j.val = 0 at hv
  omega

private theorem actual_short_vertex_ne_line (j : Fin 6) (hj : 0 < j.val) :
    shortVertices j ≠ lineV := by
  intro h'
  have he : j = 0 := vertices_simple.2.1 (show shortVertices j = shortVertices 0 from h')
  have hv := congrArg Fin.val he
  change j.val = 0 at hv
  omega

private theorem actual_swift_internal_vertex_HOne_and_peel
    (o : Old a h) (l : LabelFrame.Atlas V)
    (d : ModifiedFamily.Simultaneous a h) (r : CurveField.Rational V)
    (g : Diagram a h ψ θ) (A : Vertex) (hA : A ≠ lineV) :
    let J := actualSwiftVertexIdeal a h ψ A
    let L := (actual_swift_strict_cartier a h).toInvertibleSheaf
    Subsingleton (Cohomology ((Scheme.Modules.pullback J.subschemeι).obj L.obj) 1) ∧
    ∀ (I : (AlphaActualSecond V t).IdealSheafData)
      (q : SpecOf K ⟶ J.subscheme),
      q ≫ (J.subschemeι ≫ (diskMap V t ≫ CurveEuler.fieldMap K)) = 𝟙 _ →
      ∀ (e : (I ⊔ J).subscheme ≅ q.ker.subscheme),
        e.hom ≫ q.ker.subschemeι =
          AlgebraicGeometry.Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right) →
      Subsingleton (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj L.obj) 1) →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (I ⊓ J).subschemeι).obj L.obj) 1) := by
  intro J L
  let : (AlphaActualSecond V t).Over (SpecOf K) := CurveEuler.groundOver V t
  let : J.subscheme.Over (SpecOf K) := ⟨J.subschemeι ≫ (diskMap V t ≫ CurveEuler.fieldMap K)⟩
  have hProfile :
      (∃ E : J.subscheme ≅ projectiveLine K,
        E.hom ≫ projectiveLine K ↘ SpecOf K = J.subscheme ↘ SpecOf K) ∧
        ((InvertibleSheaf.pullback J.subschemeι).obj L).eulerDegree K =
          Sum.elim (fun (_ : Option (Fin 9)) ↦ (1 : ℤ)) (fun (_ : Fin 11) ↦ 0) A :=
    actual_swift_internal_vertex_conormal_profile o l d r g A hA
  obtain ⟨⟨E,hE⟩,hdeg⟩ := hProfile
  let : E.hom.IsOver (SpecOf K) := (Scheme.Hom.isOver_iff _).mpr hE
  let : IsProper (J.subscheme ↘ SpecOf K) := by
    rw [← hE]
    infer_instance
  let : SmoothOfRelativeDimension 1 (J.subscheme ↘ SpecOf K) :=
    E.smoothOfRelativeDimension_one_of_projectiveLine
  let : GeometricallyConnected (J.subscheme ↘ SpecOf K) :=
    E.geometricallyConnected_of_projectiveLine
  have hV : CurveEuler.Value K (CurveEuler.O J.subscheme) 1 1 :=
    (CurveEuler.reference K).move E.inv (by
      rw [← hE, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
  let : Subsingleton (Cohomology (InvertibleSheaf.trivial J.subscheme).obj 1) :=
    hV.vanish 1 le_rfl
  have hgenus : Module.finrank K (Cohomology (InvertibleSheaf.trivial J.subscheme).obj 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hdeg' : 0 ≤ ((InvertibleSheaf.pullback J.subschemeι).obj L).eulerDegree K := by
    rw [hdeg]
    cases A <;> norm_num
  have hgt : 2 * (Module.finrank K (Cohomology (InvertibleSheaf.trivial J.subscheme).obj 1) : ℤ) - 2 <
      ((InvertibleSheaf.pullback J.subschemeι).obj L).eulerDegree K := by
    rw [hgenus]
    omega
  refine ⟨?_, ?_⟩
  · rw [← InvertibleSheaf.pullback_obj_obj J.subschemeι L]
    exact InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree
      ((InvertibleSheaf.pullback J.subschemeι).obj L) hgt
  · intro I q hq e he hOld
    exact actual_native_rational_end_peel_HOne K I J L hgenus q hq e he hOld hdeg'

theorem actual_swift_long_internal_prefix_conormal_HOne_zero
    (o : Old a h) (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (d : ModifiedFamily.Simultaneous a h) (r : CurveField.Rational V)
    (g : Diagram a h ψ θ) (n : ℕ) (hn : n ≤ 14) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback
      (actualSwiftLongPrefix a h ψ actualSwiftLongInternalOrder n).subschemeι).obj
        (actual_swift_strict_cartier a h).toInvertibleSheaf.obj) 1) := by
  let L := (actual_swift_strict_cartier a h).toInvertibleSheaf
  induction n with
  | zero =>
    have hA := actual_long_vertex_ne_line (actualSwiftLongInternalOrder 0) (by
      rw [actual_long_internal_order_val 0 (by omega)]
      omega)
    exact (actual_swift_internal_vertex_HOne_and_peel o l d r g
      (longVertices (actualSwiftLongInternalOrder 0)) hA).1
  | succ n ih =>
    have hnn : n+1 ≤ 14 := hn
    have hval (i : ℕ) (hi : i ≤ n+1) :
        (actualSwiftLongInternalOrder i).val = i+1 :=
      actual_long_internal_order_val i (by omega)
    have hPositive (i : ℕ) (hi : i ≤ n+1) :
        0 < (actualSwiftLongInternalOrder i).val := by
      rw [hval i hi]
      omega
    have hAdjacent :
        (actualSwiftLongInternalOrder n).val + 1 =
          (actualSwiftLongInternalOrder (n+1)).val ∨
        (actualSwiftLongInternalOrder (n+1)).val + 1 =
          (actualSwiftLongInternalOrder n).val := by
      left
      rw [hval n (by omega), hval (n+1) le_rfl]
    have hFurther (i : ℕ) (hi : i ≤ n) (hne : i ≠ n) :
        (actualSwiftLongInternalOrder i).val + 1 <
          (actualSwiftLongInternalOrder (n+1)).val ∨
        (actualSwiftLongInternalOrder (n+1)).val + 1 <
          (actualSwiftLongInternalOrder i).val := by
      left
      rw [hval i (by omega), hval (n+1) le_rfl]
      omega
    let I := actualSwiftLongPrefix a h ψ actualSwiftLongInternalOrder n
    let A := longVertices (actualSwiftLongInternalOrder (n+1))
    let J := actualSwiftVertexIdeal a h ψ A
    have hA : A ≠ lineV :=
      actual_long_vertex_ne_line _ (hPositive (n+1) le_rfl)
    obtain ⟨q, _hqRead, hq, e, he⟩ := actual_swift_long_ordered_prefix_endpoint o s l
      actualSwiftLongInternalOrder n n le_rfl hPositive hAdjacent hFurther
    have hOld : Subsingleton (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj L.obj) 1) :=
      ih (by omega)
    change Subsingleton (Cohomology ((Scheme.Modules.pullback (I ⊓ J).subschemeι).obj L.obj) 1)
    exact (actual_swift_internal_vertex_HOne_and_peel o l d r g A hA).2 I q hq e he hOld

theorem actual_swift_short_internal_prefix_conormal_HOne_zero
    (o : Old a h) (s : SwiftSections a h ψ) (l : LabelFrame.Atlas V)
    (d : ModifiedFamily.Simultaneous a h) (r : CurveField.Rational V)
    (g : Diagram a h ψ θ) (n : ℕ) (hn : n ≤ 4) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback
      (actualSwiftShortPrefix a h ψ actualSwiftShortInternalOrder n).subschemeι).obj
        (actual_swift_strict_cartier a h).toInvertibleSheaf.obj) 1) := by
  let L := (actual_swift_strict_cartier a h).toInvertibleSheaf
  induction n with
  | zero =>
    have hA := actual_short_vertex_ne_line (actualSwiftShortInternalOrder 0) (by
      rw [actual_short_internal_order_val 0 (by omega)]
      omega)
    exact (actual_swift_internal_vertex_HOne_and_peel o l d r g
      (shortVertices (actualSwiftShortInternalOrder 0)) hA).1
  | succ n ih =>
    have hnn : n+1 ≤ 4 := hn
    have hval (i : ℕ) (hi : i ≤ n+1) :
        (actualSwiftShortInternalOrder i).val = i+1 :=
      actual_short_internal_order_val i (by omega)
    have hPositive (i : ℕ) (hi : i ≤ n+1) :
        0 < (actualSwiftShortInternalOrder i).val := by
      rw [hval i hi]
      omega
    have hAdjacent :
        (actualSwiftShortInternalOrder n).val + 1 =
          (actualSwiftShortInternalOrder (n+1)).val ∨
        (actualSwiftShortInternalOrder (n+1)).val + 1 =
          (actualSwiftShortInternalOrder n).val := by
      left
      rw [hval n (by omega), hval (n+1) le_rfl]
    have hFurther (i : ℕ) (hi : i ≤ n) (hne : i ≠ n) :
        (actualSwiftShortInternalOrder i).val + 1 <
          (actualSwiftShortInternalOrder (n+1)).val ∨
        (actualSwiftShortInternalOrder (n+1)).val + 1 <
          (actualSwiftShortInternalOrder i).val := by
      left
      rw [hval i (by omega), hval (n+1) le_rfl]
      omega
    let I := actualSwiftShortPrefix a h ψ actualSwiftShortInternalOrder n
    let A := shortVertices (actualSwiftShortInternalOrder (n+1))
    let J := actualSwiftVertexIdeal a h ψ A
    have hA : A ≠ lineV :=
      actual_short_vertex_ne_line _ (hPositive (n+1) le_rfl)
    obtain ⟨q, _hqRead, hq, e, he⟩ := actual_swift_short_ordered_prefix_endpoint o s l
      actualSwiftShortInternalOrder n n le_rfl hPositive hAdjacent hFurther
    have hOld : Subsingleton (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj L.obj) 1) :=
      ih (by omega)
    change Subsingleton (Cohomology ((Scheme.Modules.pullback (I ⊓ J).subschemeι).obj L.obj) 1)
    exact (actual_swift_internal_vertex_HOne_and_peel o l d r g A hA).2 I q hq e he hOld

end
end EPI.Incidence.Coble.RulingPoint
