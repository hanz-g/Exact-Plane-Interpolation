import EPINativeOriginalSwiftBridgeSecondExceptionalDegree
import EPINativeActualOriginalFastIdealCenterDegree
import EPINativeOriginalSwiftModelConormal

/-! The genuine fast strict ideal on every original marked bridge has
degree zero: its total transform line has degree 22 and the second
exceptional line degree two. This is the same modified family and
same psi as the 16/6 native circuit geometry. -/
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

theorem actual_swift_bridge_conormal_degree
    (o : Old a h) (l : LabelFrame.Atlas V)
    (d : ModifiedFamily.Simultaneous a h) (r : CurveField.Rational V)
    (g : Diagram a h ψ θ) (j : Fin 11) :
    let _ : (FiberEquation.center V).subscheme.Over (SpecOf K) := ⟨SmoothFiber.centerMap V⟩
    ((InvertibleSheaf.pullback (ψ j)).obj
      (actual_swift_strict_cartier a h).toInvertibleSheaf).eulerDegree K = 0 := by
  intro overZ
  let Z := (FiberEquation.center V).subscheme
  let : Z.Over (SpecOf K) := overZ
  let : IsIntegral Z := IntegralFiber.integral_center a
  let : ConnectedSpace Z := inferInstance
  let : IsProper (Z ↘ SpecOf K) := SmoothFiber.center_proper V
  let : SmoothOfRelativeDimension 1 (Z ↘ SpecOf K) := SmoothFiber.center_smooth a
  let L : LineBundleClass Z :=
    mk ((InvertibleSheaf.pullback (ψ j)).obj (actual_swift_strict_cartier a h).toInvertibleSheaf)
  let A : LineBundleClass Z := LineBundleClass.pullback
    ((FiberEquation.center V).subschemeι ≫ t) (mk a.family.surface.1.isEffectiveCartier.toInvertibleSheaf)
  let B : LineBundleClass Z := LineBundleClass.pullback (ψ j)
    (mk (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf)
  have hA : eulerDegree K A = 22 := by
    change eulerDegree K (LineBundleClass.pullback
      ((FiberEquation.center V).subschemeι ≫ t)
        (mk a.family.surface.1.isEffectiveCartier.toInvertibleSheaf)) = 22
    rw [pullback_mk, eulerDegree_mk]
    exact actual_original_fast_ideal_center_degree a h
  have hB : eulerDegree K B = 2 := by
    change eulerDegree K (LineBundleClass.pullback (ψ j)
      (mk (alpha_actual_second_exceptional_cartier (V:=V) (t:=t)).toInvertibleSheaf)) = 2
    rw [pullback_mk, eulerDegree_mk]
    exact actual_swift_bridge_second_exceptional_degree o l d r g j
  have hAbove : ψ j ≫ alphaActualSecondProjection V t = (FiberEquation.center V).subschemeι ≫ t :=
    g.swift.above j
  have hR := actual_swift_model_conormal_component_class a h (ψ j)
  rw [hAbove] at hR
  have hClass : L = A / B ^ 11 := hR
  have hProd : L * B ^ 11 = A := eq_div_iff_mul_eq'.mp hClass
  have hPow (n : ℕ) : eulerDegree K (B ^ n) = (n : ℤ) * 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, eulerDegree_mul_of_smooth, ih, hB]; omega
  have hSum := congrArg (fun P : LineBundleClass Z ↦ eulerDegree K P) hProd
  rw [eulerDegree_mul_of_smooth, hPow, hA] at hSum
  rw [← eulerDegree_mk]
  change eulerDegree K L = 0
  omega

end
end EPI.Incidence.Coble.RulingPoint
