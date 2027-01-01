import EPINativeOriginalSwiftOldExceptionalVertexConormalDegree
import EPIPaperIActualOldCenterSignedPicardClass
import EPIPaperIActualStrictLine
import EPIPaperIActualOriginalFirstStrictSexticWeightedTensorInverse

/-! Actual common central vertex of both original fast circuits.
The old strict coordinate line has signed class -(H-E0) on the
same old ten-marked plane, whence its own conormal degree is zero.
The exact original old branch isolation transports that degree to
the actual strict fast conormal on its central marked P¹. -/
namespace EPI.Incidence.Coble.ModifiedCentre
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

open EPI.Incidence.Coble.ProjCoordinates (graded lin)
open EPI.Incidence.Coble.FirstNormalNativeLine
open EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.SectionCurve (Oplus total strictClass)
open EPI.Incidence.Coble.Hartogs
open TauCeti.AlgebraicGeometry.Chow
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra Hartogs.over

omit [IsAlgClosed K] in
theorem actual_original_old_strict_coordinate_line_signed_class
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    mk a.central.line.toInvertibleSheaf =
      Lattice.signed (sites_injective e) (-Cusp.systemClass 1 1 0) := by
  let i := sites_injective e
  let d := h.apart
  let p := down (specialList e)
  let I := FiberEquation.line K
  let C := FiberEquation.oldLine e
  let H := ExceptionalWeight.weight (specialList e) FiberEquation.lineOrders
  have hX : (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) K) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  let hI : I.IsEffectiveCartier :=
    actual_original_first_homogeneous_plane_ideal_cartier K (MvPolynomial.isHomogeneous_X K (1 : Fin 3)) hX
  let hC : C.IsEffectiveCartier := a.central.line
  let hH : H.IsEffectiveCartier := ExceptionalWeight.cartier d _
  have hProduct : I.comap p = H * C := FiberEquation.line_factor d
  let hIC : (I.comap p).IsEffectiveCartier :=
    hProduct.symm ▸ TauCeti.isEffectiveCartier_mul hH hC
  have hcover : (⨆ j : ULift.{u} (Fin (2+1)),
      Proj.basicOpen (graded K 2) (MvPolynomial.X j.down)) = ⊤ := by
    have r := ProjCoordinates.open_union K 2
    simp only [ProjCoordinates.inclusion_range] at r
    exact top_unique (r.ge.trans (iSup_le (fun j => le_iSup
      (fun k : ULift.{u} (Fin (2+1)) => SectionCurve.patch (R:=K) k.down) (ULift.up j))))
  let N : InvertibleSheaf (ProjectiveMarks.Plane K) :=
    ⟨Proj.twistingSheaf (graded K 2) (-1),
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun j : ULift.{u} (Fin (2+1)) => MvPolynomial.X j.down)
        (fun j => lin K j.down) hcover (-1)⟩
  have hN : mk N = (mk (Oplus K 2 1))⁻¹ := by
    have q := Proj.lineBundleClass_twistingSheaf_eq_zpow (𝒜:=graded K 2)
      (fun j : ULift.{u} (Fin (2+1)) => MvPolynomial.X j.down)
      (fun j => lin K j.down) hcover (-1)
    change mk N = mk (Oplus K 2 1) ^ (-1 : ℤ) at q
    simpa only [zpow_neg_one] using q
  obtain ⟨u,_⟩ := actual_original_first_homogeneous_ideal_is_negative_twist K
    (MvPolynomial.isHomogeneous_X K (1 : Fin 3)) hX
  have hIclass : mk hI.toInvertibleSheaf = mk N := mk_eq_mk_iff.mpr ⟨u.symm⟩
  have hProd : LineBundleClass.pullback p (mk hI.toInvertibleSheaf) =
      mk hH.toInvertibleSheaf * mk hC.toInvertibleSheaf :=
    (hI.pullback_mk_toInvertibleSheaf (g:=p) hIC).trans
      (Lattice.exceptional_add hH hC hIC hProduct)
  let P : LineBundleClass (central e) := LineBundleClass.pullback p (mk (Oplus K 2 1))
  have hEq : P⁻¹ = mk hH.toInvertibleSheaf * mk hC.toInvertibleSheaf := by
    rw [hIclass,hN,LineBundleClass.pullback_inv] at hProd
    exact hProd
  have hSol : mk hC.toInvertibleSheaf = (P * mk hH.toInvertibleSheaf)⁻¹ := by
    calc
      _ = (mk hH.toInvertibleSheaf)⁻¹ *
          (mk hH.toInvertibleSheaf * mk hC.toInvertibleSheaf) := by
        rw [← mul_assoc, inv_mul_cancel, one_mul]
      _ = (mk hH.toInvertibleSheaf)⁻¹ * P⁻¹ :=
        congrArg ((mk hH.toInvertibleSheaf)⁻¹ * ·) hEq.symm
      _ = _ := (mul_inv_rev _ _).symm
  have hD : Nonnegative (Cusp.systemClass 1 1 0) := by
    constructor
    · decide
    · intro j
      by_cases hj : j = 0 <;> simp [Cusp.systemClass,hj]
  rw [Lattice.signed_neg i (Cusp.systemClass 1 1 0), Lattice.signed_of_nonneg i hD]
  exact hSol

omit [IsAlgClosed K] in
private theorem actual_original_old_strict_coordinate_direction_degree
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    let _ : (ProjCoordinates.space K 1).Over (SpecOf K) := ⟨ProjCoordinates.ground K 1⟩
    ((InvertibleSheaf.pullback (StrictLine.lifted h.apart)).obj
      a.central.line.toInvertibleSheaf).eulerDegree K = 0 := by
  intro overP
  let P := ProjCoordinates.space K 1
  let : P.Over (SpecOf K) := overP
  let I := FiberEquation.oldLine e
  let : I.subscheme.Over (SpecOf K) := ⟨I.subschemeι ≫ family (specialList e)⟩
  let b := StrictLine.lifted h.apart
  let hI : I.IsEffectiveCartier := a.central.line
  let : IsClosedImmersion b := StrictLine.lifted_closed h.apart
  have hk : I.subschemeι.ker = b.ker :=
    I.ker_subschemeι.trans (StrictLine.lifted_kernel h.apart).symm
  let f := IsClosedImmersion.lift I.subschemeι b hk.le
  let : IsIso f := IsClosedImmersion.isIso_lift _ _ hk
  let E : P ≅ I.subscheme := asIso f
  have hf : E.hom ≫ I.subschemeι = b := IsClosedImmersion.lift_fac _ _ _
  have hg : E.hom ≫ I.subscheme ↘ SpecOf K = P ↘ SpecOf K := by
    change E.hom ≫ I.subschemeι ≫ family (specialList e) = _
    rw [← Category.assoc,hf]
    exact StrictLine.lifted_ground h.apart
  let : IsIntegral P := IsIntegral.of_isIso (CurveEuler.standard K).inv
  let : IsIntegral I.subscheme := IsIntegral.of_isIso E.hom
  let : (central e).IsProjectiveOver K := CentreCohomology.projective (specialList e)
  have hd := hI.topologicalKrullDim_subscheme_le (d:=1)
    (CentreCohomology.dimension h.apart).le
  have hCmp := classIntersectionNumber_inv_mk_toInvertibleSheaf K I hI hd (mk hI.toInvertibleSheaf)
  change classIntersectionNumber K (central e) (mk hI.toInvertibleSheaf)⁻¹
      (mk hI.toInvertibleSheaf) =
    LineBundleClass.eulerDegree K (LineBundleClass.pullback I.subschemeι (mk hI.toInvertibleSheaf)) at hCmp
  let D := Cusp.systemClass 1 1 0
  let Jc : LineBundleClass (central e) := Lattice.signed (sites_injective e) (-D)
  have hNeg : mk hI.toInvertibleSheaf = Jc :=
    actual_original_old_strict_coordinate_line_signed_class a h
  have hSigned : Jc =
      (Lattice.signed (sites_injective e) D : LineBundleClass (central e))⁻¹ :=
    Lattice.signed_neg (sites_injective e) D
  have hInv : (mk hI.toInvertibleSheaf)⁻¹ =
      (Lattice.signed (sites_injective e) D : LineBundleClass (central e)) :=
    (congrArg (fun z : LineBundleClass (central e) ↦ z⁻¹) hNeg).trans
      ((congrArg (fun z : LineBundleClass (central e) ↦ z⁻¹) hSigned).trans (inv_inv _))
  rw [hInv,hNeg] at hCmp
  have hPair : pair (Cusp.systemClass 1 1 0) (-Cusp.systemClass 1 1 0) = 0 := by
    classical
    rw [neg_pair]
    change -(1 * 1 - ∑ i : Ten,
      (if i = 0 then (1 : ℤ) else 0) * (if i = 0 then 1 else 0)) = 0
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp
    · intro i _ hi
      simp [hi]
  have hZero : LineBundleClass.eulerDegree K
      (LineBundleClass.pullback I.subschemeι (mk hI.toInvertibleSheaf)) = 0 := by
    rw [hNeg]
    exact hCmp.symm.trans ((Lattice.signed_intersection (sites_injective e)
      (Cusp.systemClass 1 1 0) (-Cusp.systemClass 1 1 0)).trans hPair)
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk]
  change LineBundleClass.eulerDegree K (LineBundleClass.pullback b (mk hI.toInvertibleSheaf)) = 0
  rw [← hf, ← LineBundleClass.pullback_comp,
    LineBundleClass.eulerDegree_pullback_of_isIso (k:=K) E.hom hg]
  exact hZero

theorem actual_swift_central_line_conormal_degree
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (o : Old a h) :
    let _ : (ProjCoordinates.space K 1).Over (SpecOf K) := ⟨ProjCoordinates.ground K 1⟩
    ((InvertibleSheaf.pullback (swiftPiece a h 0)).obj
      (actual_swift_strict_cartier a h).toInvertibleSheaf).eulerDegree K = 0 := by
  intro overP
  let P := ProjCoordinates.space K 1
  let : P.Over (SpecOf K) := overP
  let hB := actual_swift_old_branch_cartier a h 0
  have hClass : mk hB.toInvertibleSheaf = mk a.central.line.toInvertibleSheaf :=
    mk_toInvertibleSheaf_congr hB a.central.line (show branch e 0 = FiberEquation.oldLine e from rfl)
  have hParam : parametrization h.apart 0 = StrictLine.lifted h.apart := rfl
  have hDeg : eulerDegree K (LineBundleClass.pullback (parametrization h.apart 0)
      (mk hB.toInvertibleSheaf)) = 0 := by
    rw [hClass,hParam,pullback_mk,eulerDegree_mk]
    exact actual_original_old_strict_coordinate_direction_degree a h
  obtain ⟨u⟩ := actual_swift_old_conormal_component_iso a h o 0
  calc
    _ = ((InvertibleSheaf.pullback (parametrization h.apart 0)).obj
      hB.toInvertibleSheaf).eulerDegree K := InvertibleSheaf.eulerDegree_congr K u
    _ = eulerDegree K (LineBundleClass.pullback (parametrization h.apart 0)
      (mk hB.toInvertibleSheaf)) := by rw [pullback_mk,eulerDegree_mk]
    _ = 0 := hDeg

end
end EPI.Incidence.Coble.ModifiedCentre
