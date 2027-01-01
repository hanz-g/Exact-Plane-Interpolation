import EPIPaperICommonFastModelMarkedNormalization
import EPIPaperICommonSecondRankPointedUpper
import EPIPaperICommonCoordinateFourEnds
import EPIPaperICommonCoordinateSmoothSection

/-! I, §7.1. The actual contraction, the same coordinates and the direction at the mark. -/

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
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}
open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}
open FastContacts RulingPoint TauCeti.AlgebraicGeometry.Chow
open EPI.Mixed EPI.Elliptic
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
    {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}
open SpecialUnion (parametrization)
variable (o : Old a h) (l : LabelFrame.Atlas V) (d : ModifiedFamily.Simultaneous a h)
  (r : CurveField.Rational V) (g : Diagram a h ψ θ)
attribute [local instance] CurveEuler.groundOver
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

section
/-! I, §7.1. The actual contraction with one projective coordinate and the neighbourhood used for marking. -/
open ProjCoordinates (space ground)
variable (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate

include o l d r g x in
theorem marked_coordinates (q : IsPullback k b y.base (origin K)) :
    let B := swiftStrict V t ⊔ SpecialUnion.special V t
    ∃ z : FourPoint (ground K 1) x.specialPoint b,
      Nonempty (Reciprocal z) ∧ (x.specialPoint ≫ z.ν).ker = (x.section₀ ≫ y.c).ker.comap k ∧
      (∃ U : y.target.affineOpens, ⊤ ≤ (x.section₀ ≫ y.c) ⁻¹ᵁ U.val ∧
        SmoothOfRelativeDimension 1 (U.val.ι ≫ y.base) ∧ k ⁻¹ᵁ U.val ≤ z.O) ∧
      ∃ w : B.subscheme ⟶ Z, IsContraction w ∧
        IsPullback (actualSwiftScalarCentralToTotal V t) w y.c k ∧
        ∃ i : space K 1 ⟶ B.subscheme, IsClosedImmersion i ∧ i ≫ w = z.ν ∧
          i ≫ B.subschemeι = swiftPiece a h (OldNodes.position none) ∧
          (∀ u, z.q u ≫ i ≫ B.subschemeι = swiftPoint a h (ends u)) := by
  intro B
  obtain ⟨z,e,m⟩ := marked_normalization o l d r g x y q
  have := y.proper
  have : IsProper b := MorphismProperty.of_isPullback q inferInstance
  have : IsClosedImmersion (origin K) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  have : IsClosedImmersion k := MorphismProperty.of_isPullback q.flip inferInstance
  obtain ⟨_,_,_,s,_,_,V₀,h₀,_,_,j⟩ := x.coarse y
  have n : (x.specialPoint ≫ z.ν) ≫ b = 𝟙 _ := by rw [Category.assoc,z.base,z.mark]
  obtain ⟨U,hU,_,aU,kU⟩ := marked_open (O:=z.O) q s n h₀ j e z.inside
  exact ⟨z,situated_both z (CurveEuler.standard K) (CurveEuler.standard_ground K),e,
    ⟨U,hU,aU,kU⟩,m⟩
end

section
/-! I, §7.1. Use the actual marked section and the common coordinate in the two rank tests. -/
open ProjCoordinates (space ground)
variable (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))

open EPI.FastChain EPI.FastChain.Coordinate
open EPI.FastChain.FirstRank (FourEnds reframe)
open EPI.FastChain.SecondRank (OverField)
variable {Z : Scheme.{u}} [Z.Over (SpecOf K)] [IsSeparated (Z ↘ SpecOf K)]
    {k : Z ⟶ y.target} {m : ℕ} {H : Pole.Branches} {E : ℤ}

theorem marked_test {z : FourPoint (ground K 1) x.specialPoint (Z ↘ SpecOf K)}
    (u : Reciprocal z) (e : (x.specialPoint ≫ z.ν).ker = (x.section₀ ≫ y.c).ker.comap k)
    {U : Z.Opens} (r : IsAffineOpen U) (j : U ⟶ z.O) {M : Z.Modules}
    (D : LineCover.Frame M U (Fin (m+1))) (F : LineCover.Frame M z.O (Fin (m+1)))
    (c : FourEnds F u.α H E) {B : ModuleCat.{u} Γ(Z,U)}
    (P Q : Module.Basis Bool Γ(Z,U) B)
    (v : ∀ i, shrink M j (F i) = reframe D P Q i)
    (hP : Q.repr (P true - P false) true ∈ ((x.specialPoint ≫ z.ν).ker.ideal ⟨U,r⟩)^3) :
    ∃ L : FirstRank.Marked D r ((x.section₀ ≫ y.c).ker.comap k) u.z H E, OverField L := by
  have hX := u.toChart.center_mem
  rw [e] at hP hX
  exact ⟨⟨z.O,j,u.α,F,c,hX,B,P,Q,v,hP⟩,over_field u.toChart⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
