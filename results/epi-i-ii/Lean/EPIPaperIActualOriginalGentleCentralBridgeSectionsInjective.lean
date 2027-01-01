import EPIPaperIActualOriginalGentlePrimitiveComponentZeros
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
import EPIPullVanishing

/-! On the entire original schematic central two-gon, every section of the actual conormal is detected by its restriction to the bridge alone. If the bridge restriction vanishes, the old degree-one restriction has two distinct zeros and therefore vanishes. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict Old)
open EPI.Incidence.Coble.RulingPoint (Diagram)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal special gentlePiece gentleBridge)
open EPI.Incidence.Coble.Thickness (diskMap)
attribute [local instance] CurveEuler.groundOver
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]

variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}

variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

open EPI.Incidence.Coble.OldNodes (CopiesOf inj star)
open EPI.Incidence.Coble.ModifiedCentre (seam)

theorem actual_original_gentle_central_bridge_sections_injective
    (o : Old a h) (g : Diagram a h ψ θ) :
    let M := actualOriginalGentleConormalBundle a h
    let L := (InvertibleSheaf.pullback (actualGentleCentralToTotal V t)).obj M
    Function.Injective ((actualGentleCentralBridge o g).pullbackSections L.obj ⊤) := by
  intro M L
  let j := actualGentleCentralToTotal V t
  let u := actualGentleCentralOld o
  let w := actualGentleCentralBridge o g
  let Lo := (InvertibleSheaf.pullback u).obj L
  let Lo' := (InvertibleSheaf.pullback (actualOriginalGentleOldComponent o)).obj M
  obtain ⟨ho,hb,_,_,_⟩ := actual_original_gentle_central_factors o g
  obtain ⟨l,r,he,_,hinj⟩ := actual_original_gentle_component_nodes o g
  have hNode (b : Bool) : l b ≫ u = r b ≫ w := by
    apply (cancel_mono j).1
    rw [Category.assoc,Category.assoc,ho,hb,he b]
  have hClass : mk Lo = mk Lo' := calc
    _ = LineBundleClass.pullback u (mk L) := (LineBundleClass.pullback_mk u L).symm
    _ = LineBundleClass.pullback u (LineBundleClass.pullback j (mk M)) :=
      congrArg (LineBundleClass.pullback u) (LineBundleClass.pullback_mk j M).symm
    _ = LineBundleClass.pullback (u ≫ j) (mk M) := LineBundleClass.pullback_comp u j _
    _ = _ := (congrArg (fun k => LineBundleClass.pullback k (mk M)) ho).trans
      (LineBundleClass.pullback_mk _ M)
  let eO := (mk_eq_mk_iff.mp hClass).some
  have hKernel (t₀ : Γ(L.obj,⊤)) (hw : w.pullbackSections L.obj ⊤ t₀ = 0) : t₀ = 0 := by
    apply actual_original_gentle_central_section_detection o g t₀ _ hw
    by_contra hO
    let v₀ := u.pullbackSections L.obj ⊤ t₀
    let v₁ := eO.hom.app ⊤ v₀
    have hv₁ : v₁ ≠ 0 := by
      intro hz
      apply hO
      exact (ConcreteCategory.bijective_of_isIso (eO.hom.app ⊤)).injective
        (hz.trans (map_zero (eO.hom.app ⊤).hom).symm)
    let I := Lo.zeroIdealSheaf v₀
    have hIeq : Lo'.zeroIdealSheaf v₁ = I := Lo.zeroIdealSheaf_hom_app eO v₀
    have hi : IsIso (I.subschemeι ≫ ProjCoordinates.ground K 1) := by
      rw [← hIeq]
      exact actual_original_gentle_old_section_zero_is_rational_point o v₁ hv₁
    have hTest (b : Bool) : (l b).pullbackSections Lo.obj ⊤ v₀ = 0 ↔
        (r b).pullbackSections ((InvertibleSheaf.pullback w).obj L).obj ⊤
          (w.pullbackSections L.obj ⊤ t₀) = 0 :=
      (Hartogs.comp_zero (l b) u (hNode b) L.obj t₀).trans
        (Hartogs.comp_zero (r b) w rfl L.obj t₀).symm
    have hk (b : Bool) : I ≤ (l b).ker := by
      apply (SectionCurve.le_kernel I (l b)).mp
      apply (SectionCurve.zero_test Lo v₀ (l b)).mpr
      apply (hTest b).mpr
      rw [hw]
      exact ((r b).pullbackSections _ ⊤).map_zero
    let y (b : Bool) := IsClosedImmersion.lift I.subschemeι (l b)
      (I.ker_subschemeι.le.trans (hk b))
    have hy (b : Bool) : y b ≫ I.subschemeι = l b := IsClosedImmersion.lift_fac _ _ _
    have hv : y false (star K) = y true (star K) :=
      (I.subschemeι ≫ ProjCoordinates.ground K 1).isClosedEmbedding.injective (Subsingleton.elim _ _)
    have ht (b : Bool) : l b (star K) = I.subschemeι (y b (star K)) :=
      congrArg (fun k : SpecOf K ⟶ ProjCoordinates.space K 1 => k (star K)) (hy b).symm
    exact Bool.false_ne_true (hinj ((ht false).trans ((congrArg
      (fun q : I.subscheme => I.subschemeι q) hv).trans (ht true).symm)))
  intro x y hxy
  apply sub_eq_zero.mp
  apply hKernel
  rw [map_sub,hxy,sub_self]

end
end EPI.Incidence.Coble.ActualSecondGeometry
