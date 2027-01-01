import EPIPaperIScalarCentredPairValue

/-! Keep the central generators given by the actual degree-three map all the way to the marked family. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict)
open EPI.Incidence.Coble.CurveEuler (curveMap)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.ActualNormalConnecting (conormalBundle overClosed)
open ActualSecondGeometry
open SectionCurve (SamePair)
open Thickness (SmoothingData)
open SpecialUnion (oldIdeal gentleJoin)
open BinaryFrame
attribute [local instance] overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
attribute [local instance] EPI.Incidence.Coble.Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {μ : Geometric K} {V : Cover T (μ • s)}
variable {W : Ten → Fin 2 → PowerSeries K}
variable {t : BlowBase.central e ⟶ Surface W}
variable {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
local notation "π₀" => baseMap (gentleStrict V t) (diskMap V t)
local notation "M₀" => actualOriginalGentleConormalBundle a h
open ModifiedCentre (Old)
open RulingPoint (Diagram)
open AlgebraicGeometry.Scheme.Modules
open EPI.Elliptic.MarkedCubic
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}
open Branch
open SpecialUnion (gentlePiece)
open ModifiedCentre (seam)
open OldNodes (star)
attribute [local instance] CurveEuler.groundOver
variable (o : Old a h) (g : Diagram a h ψ θ)
    (M : InvertibleSheaf (gentleStrict V t).subscheme) {z : Γ(M.obj,⊤)}
local notation "F₀" => gentleStrict V t ⊔ SpecialUnion.special V t
local notation "i₀" => actualGentleCentralToTotal V t
attribute [local instance] baseLaurent geometricAlgebraic
variable {A : MarkedRows v f s}
    (L : A.RelativePole (actualOriginalGentleConormalBundle a h)
      (baseMap (gentleStrict V t) (diskMap V t)))
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    {E : InvertibleSheaf A.G.ideal.subscheme}
    (j : (Scheme.Modules.pullback L.q).obj M.obj ≅ E.obj)
local notation "k₀" => Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
variable {H : LineBundleClass (gentleStrict V t).subscheme} {D : Div}
open LineBundleClass
open RulingPoint Cusp
variable (m : OldNodes.Marking o)
open EPI.Elliptic (first_identity)
open EPI.Mixed (numbers)
variable {b : Surface (coordsOf v) ⟶ Surface W}
    {l : Surface (coordsOf v) ⟶ AlphaActualSecond V t}
    {q : A.G.ideal.subscheme ⟶ (gentleStrict V t).subscheme}
open Lift
variable {Icut : A.G.ideal.subscheme.IdealSheafData}
attribute [local instance] oldProjectiveOver
open EPI.Incidence.Image (wedge)
open EPI.Incidence.Coble.SlowContacts (endVector)

open EPI.CobleOppositeRuling EPI.NativeConormalRatio
open EPI.Incidence.Coble.FirstNormalNativeConductor



open EPI.NativeCartierSection

structure MarkedRows.RelativePole.Primitive : Prop where
  xUnit : L.O ⁻¹ᵁ ((M₀).objTensorPow 2).obj.nonvanishingLocus L.x = ⊤
  yUnit : L.O ⁻¹ᵁ ((M₀).objTensorPow 3).obj.nonvanishingLocus L.y = ⊤

theorem MarkedRows.original_primitive (A : MarkedRows v f s)
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2) :
    ∃ L : A.RelativePole M₀ π₀, A.OverMarks a L.q ∧ L.Primitive := by
  obtain ⟨q,sq,⟨j⟩,cmp⟩ := A.marked_fibre hμ d
  obtain ⟨z,hz,hf,hI,_,O,hO,hk,x,hx,y,hy,_⟩ :=
    actual_original_gentle_degree_three_projective_map o m g hμ d N hi hs he data
  obtain ⟨c,_,l,eq,_⟩ :=
    actual_original_gentle_primitive_chart_cubic_kernel
      o m g hμ d N hi hs he data z hz hf hI O hO hk x hx y hy
  obtain ⟨_,u,w,b⟩ :=
    actual_original_gentle_origin_geometric_field_point data z hf O hO hk x hx y hy
  have nz : z ≠ 0 := by
    intro h₀
    rw [h₀,map_zero] at hz
    exact hz rfl
  have inj := A.same_fibre_injective q sq data M₀
  rw [same_generic K] at sq u w b
  refine ⟨⟨q,sq,j,z,x,y,O,hO,hk,fun H => nz (inj (H.trans
    ((q.pullbackSections (M₀).obj ⊤).map_zero).symm)),u,w,b,c,l,eq⟩,cmp,?_⟩
  let _ : (F₀).subscheme.Over (Spec (.of K)) :=
    ⟨(F₀).subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K)⟩
  have H : IsPullback i₀ ((F₀).subscheme ↘ Spec (.of K)) π₀ k₀ :=
    CurveEuler.central_square (e := rfl) data.central (gentleStrict V t)
  exact ⟨(O.nonvanishingLocus_pullbackSections x).symm.trans
    (actual_native_trait_origin_generator_of_central K π₀ O i₀
      ((F₀).subscheme ↘ Spec (.of K)) H ((M₀).zeroIdealSheaf z) hf hO hk
      ((M₀).objTensorPow 2) x hx).1,
    (O.nonvanishingLocus_pullbackSections y).symm.trans
    (actual_native_trait_origin_generator_of_central K π₀ O i₀
      ((F₀).subscheme ↘ Spec (.of K)) H ((M₀).zeroIdealSheaf z) hf hO hk
      ((M₀).objTensorPow 3) y hy).1⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
