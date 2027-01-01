import EPIPaperIActualOriginalGentlePoleProductGenerators

/-! The actual geometric generic point of the original relative Cartier origin O, on the same
gentle total. The primitive z vanishes there and its two chosen native pole generators
x₂,y₃ generate there. This supplies the honest local frame and field evaluation input needed
for the exact polynomial kernel; no new marking or point. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped AlgebraicGeometry TensorProduct Matrix
open TopologicalSpace
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict Old)
open EPI.Incidence.Coble.RulingPoint (Diagram)
open EPI.Incidence.Coble.CurveEuler (curveMap)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.ActualNormalConnecting (conormalBundle overClosed)
open EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry.Scheme.Modules
attribute [local instance] Hartogs.over overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativePushforwardGlobalSectionsCokernel
universe u
attribute [local instance 2100] Field.toCommRing
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {μ : Geometric K} {V : Cover T (μ • s)}
variable {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

attribute [local instance] CurveEuler.groundOver
open EPI.Incidence.Coble.SpecialUnion (oldIdeal gentleJoin special)
open EPI.Incidence.Coble.Thickness (SmoothingData)

open EPI.Incidence.Coble.OldNodes (star)

variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}


open EPI.NativeCartierSection

theorem actual_original_gentle_origin_geometric_field_point
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (z : Γ((actualOriginalGentleConormalBundle a h).obj,⊤))
    (hf : IsIso (((actualOriginalGentleConormalBundle a h).zeroIdealSheaf z).subschemeι ≫
      baseMap (gentleStrict V t) (diskMap V t)))
    (O : Spec (.of (PowerSeries K)) ⟶ (gentleStrict V t).subscheme)
    (hO : O ≫ baseMap (gentleStrict V t) (diskMap V t) = 𝟙 _)
    (hk : O.ker = (actualOriginalGentleConormalBundle a h).zeroIdealSheaf z)
    (x : Γ(((actualOriginalGentleConormalBundle a h).objTensorPow 2).obj,⊤))
    (hx : let M := actualOriginalGentleConormalBundle a h
          let j := actualGentleCentralToTotal V t
          let I := M.zeroIdealSheaf z
          let P := M.objTensorPow 2
          (I.comap j).subschemeι.pullbackSections ((Scheme.Modules.pullback j).obj P.obj) ⊤
            (j.pullbackSections P.obj ⊤ x) ≠ 0)
    (y : Γ(((actualOriginalGentleConormalBundle a h).objTensorPow 3).obj,⊤))
    (hy : let M := actualOriginalGentleConormalBundle a h
          let j := actualGentleCentralToTotal V t
          let I := M.zeroIdealSheaf z
          let P := M.objTensorPow 3
          (I.comap j).subschemeι.pullbackSections ((Scheme.Modules.pullback j).obj P.obj) ⊤
            (j.pullbackSections P.obj ⊤ y) ≠ 0) :
    let D := gentleStrict V t
    let M := actualOriginalGentleConormalBundle a h
    let p := baseMap D (diskMap V t)
    let q := PlaneBase.ofRing (genericMap K) ≫ O
    let ξ := q (IsLocalRing.closedPoint (Geometric K))
    q ≫ p = PlaneBase.ofRing (genericMap K) ∧
      ξ ∉ M.obj.nonvanishingLocus z ∧
      ξ ∈ (M.objTensorPow 2).obj.nonvanishingLocus x ∧
      ξ ∈ (M.objTensorPow 3).obj.nonvanishingLocus y := by
  intro D M p q ξ
  have : IsProper p := data.family.proper
  have : IsClosedImmersion O := O.isClosedImmersion_of_comp_eq_id hO
  let I := M.zeroIdealSheaf z
  have hRange : (I.support : Set D.subscheme) = Set.range O := by
    change (((actualOriginalGentleConormalBundle a h).zeroIdealSheaf z).support : Set D.subscheme) = Set.range O
    rw [← hk,Scheme.Hom.support_ker,O.isClosedEmbedding.isClosed_range.closure_eq]
  have hξI : ξ ∈ I.support := by
    change ξ ∈ (I.support : Set D.subscheme)
    rw [hRange]
    exact ⟨PlaneBase.ofRing (genericMap K) (IsLocalRing.closedPoint (Geometric K)),rfl⟩
  have hzξ : ξ ∉ M.obj.nonvanishingLocus z :=
    fun h => ((M.notMem_support_zeroIdealSheaf_iff z ξ).mpr h) hξI
  let F := gentleStrict V t ⊔ SpecialUnion.special V t
  let _ : F.subscheme.Over (Spec (.of K)) :=
    ⟨F.subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K)⟩
  let j := actualGentleCentralToTotal V t
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  have H : IsPullback j (F.subscheme ↘ Spec (.of K)) p c :=
    CurveEuler.central_square (e := rfl) data.central D
  have hX : O ⁻¹ᵁ (M.objTensorPow 2).obj.nonvanishingLocus x = ⊤ :=
    (O.nonvanishingLocus_pullbackSections x).symm.trans
      (actual_native_trait_origin_generator_of_central K p O j
        (F.subscheme ↘ Spec (.of K)) H (M.zeroIdealSheaf z) hf hO hk (M.objTensorPow 2) x hx).1
  have hY : O ⁻¹ᵁ (M.objTensorPow 3).obj.nonvanishingLocus y = ⊤ :=
    (O.nonvanishingLocus_pullbackSections y).symm.trans
      (actual_native_trait_origin_generator_of_central K p O j
        (F.subscheme ↘ Spec (.of K)) H (M.zeroIdealSheaf z) hf hO hk (M.objTensorPow 3) y hy).1
  refine ⟨?_,hzξ,?_,?_⟩
  · change (PlaneBase.ofRing (genericMap K) ≫ O) ≫ p = PlaneBase.ofRing (genericMap K)
    rw [Category.assoc,hO,Category.comp_id]
  · change PlaneBase.ofRing (genericMap K) (IsLocalRing.closedPoint (Geometric K)) ∈
      O ⁻¹ᵁ (M.objTensorPow 2).obj.nonvanishingLocus x
    rw [hX]
    exact Opens.mem_top _
  · change PlaneBase.ofRing (genericMap K) (IsLocalRing.closedPoint (Geometric K)) ∈
      O ⁻¹ᵁ (M.objTensorPow 3).obj.nonvanishingLocus y
    rw [hY]
    exact Opens.mem_top _

end
end EPI.Incidence.Coble.ActualSecondGeometry
