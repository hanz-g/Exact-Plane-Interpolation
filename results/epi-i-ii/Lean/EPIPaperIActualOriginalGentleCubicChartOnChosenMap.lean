import EPIPaperIActualOriginalGentleDegreeSixNestedRelation
import EPIPaperIActualNativeConormalDegreeThreeCubicEquation

/-! In every chosen original |3O| frame the six labelled integral coefficients
in the section identity also give the equation on the projective chart. -/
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
open EPI.NativeConormalRatio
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




/-- Equation on the actual affine chart of a specified morphism to the plane.
The coefficients restrict from the given ring map on the total space. -/
def BaseCubicChart {R : Type u} [CommRing R] {D : Scheme.{u}} (U : D.Opens)
    (φ : D ⟶ Proj (MvPolynomial.homogeneousSubmodule (ULift.{u,0} (Fin 3)) R))
    (u : R →+* Γ(D,⊤)) (c : Fin 6 → R) : Prop :=
      let G := MvPolynomial.homogeneousSubmodule (ULift.{u,0} (Fin 3)) R
      let i₀ : ULift.{u,0} (Fin 3) := ULift.up (0 : Fin 3)
      let i₁ : ULift.{u,0} (Fin 3) := ULift.up (1 : Fin 3)
      let i₂ : ULift.{u,0} (Fin 3) := ULift.up (2 : Fin 3)
      let B := Proj.basicOpen G (MvPolynomial.X (R := R) i₀)
      ∃ hU : U ≤ φ ⁻¹ᵁ B,
        φ ⁻¹ᵁ B = U ∧
        let Xc := φ.appLE B U hU (Proj.awayToSection G (MvPolynomial.X (R := R) i₀)
          (TauCeti.MvPolynomial.awayXRatio i₀ i₁))
        let Yc := φ.appLE B U hU (Proj.awayToSection G (MvPolynomial.X (R := R) i₀)
          (TauCeti.MvPolynomial.awayXRatio i₀ i₂))
        let C := fun k : Fin 6 => D.presheaf.map U.leTop.op (u (c k))
        Yc^2 = C 0 + C 1 * Xc + C 2 * Yc + C 3 * Xc^2 + C 4 * (Xc*Yc) + C 5 * Xc^3

theorem actual_original_gentle_cubic_chart_on_chosen_map
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (z : Γ((actualOriginalGentleConormalBundle a h).obj,⊤))
    (hz : (actualGentleCentralToTotal V t).pullbackSections
      (actualOriginalGentleConormalBundle a h).obj ⊤ z ≠ 0)
    (hf : IsIso (((actualOriginalGentleConormalBundle a h).zeroIdealSheaf z).subschemeι ≫
      baseMap (gentleStrict V t) (diskMap V t)))
    (hI : ((actualOriginalGentleConormalBundle a h).zeroIdealSheaf z).IsRelativeEffectiveCartier
      (baseMap (gentleStrict V t) (diskMap V t)))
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
            (j.pullbackSections P.obj ⊤ y) ≠ 0)
    (hCover :
      let M := actualOriginalGentleConormalBundle a h
      (⨆ i : ULift.{u,0} (Fin 3), (M.objTensorPow 3).obj.nonvanishingLocus
        ((![tensorPowSection z 3,tmulRight M.obj x z,y] : Fin 3 → Γ((M.objTensorPow 3).obj,⊤)) i.down)) = ⊤) :
    let D := gentleStrict V t
    let M := actualOriginalGentleConormalBundle a h
    let p := baseMap D (diskMap V t)
    let P₃ := M.objTensorPow 3
    let s₀ : ULift.{u,0} (Fin 3) → Γ(P₃.obj,⊤) :=
      fun i => (![tensorPowSection z 3,tmulRight M.obj x z,y] : Fin 3 → Γ(P₃.obj,⊤)) i.down
    let G : ℕ → Submodule (PowerSeries K) (MvPolynomial (ULift.{u,0} (Fin 3)) (PowerSeries K)) :=
      MvPolynomial.homogeneousSubmodule (ULift.{u,0} (Fin 3)) (PowerSeries K)
    let φ : D.subscheme ⟶ Proj G := P₃.projectiveMap (I := ULift.{u,0} (Fin 3)) (R := PowerSeries K)
      s₀ ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv ≫ p.appTop).hom hCover
    ∃ c : Fin 6 → PowerSeries K, IsUnit (c 5) ∧
      (let scalar := Hartogs.scalar D.subscheme p
       let x₂₂ := native_conormal_power_product M 2 2 x x
       let x₂₃ := native_conormal_power_product M 2 3 x y
       let x₂₂₂ := native_conormal_power_product M 4 2 x₂₂ x
       let b₃ := scalar (c 0) • tensorPowSection z 3 + scalar (c 1) • tmulRight M.obj x z + scalar (c 2) • y
       let b₄ := tmulRight M.obj b₃ z + scalar (c 3) • x₂₂
       let b₅ := tmulRight M.obj b₄ z + scalar (c 4) • x₂₃
       let b₆ := tmulRight M.obj b₅ z + scalar (c 5) • x₂₂₂
       b₆ = native_conormal_power_product M 3 3 y y) ∧
      BaseCubicChart (M.obj.nonvanishingLocus z) φ
        ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv ≫ p.appTop).hom c := by
  intro D M p P₃ s₀ G φ
  obtain ⟨_,c,hc,hunit⟩ :=
    actual_original_gentle_degree_six_nested_relation
      o m g hμ d N hi hs he data z hz hf hI O hO hk x hx y hy
  let cT : PowerSeries K →+* Γ(D.subscheme,⊤) :=
    ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv ≫ p.appTop).hom
  refine ⟨c,hunit,hc,?_⟩
  exact actual_native_conormal_degree_three_cubic_equation M z x y cT c hCover hc

end
end EPI.Incidence.Coble.ActualSecondGeometry
