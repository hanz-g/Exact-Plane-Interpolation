import EPIPaperICommonTiltedJetSharp093
import EPIPaperICommonFastRankTwoTests093

/-! I, Lemma 8.1. The exact dimension after adding a point on the actual curve, also for an independent general direction. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Finset Module
universe u
variable {D : Div} {P : Powers} {z : ℚ}

section
/-! Euler characteristic before imposing the jet conditions. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse
open EPI.ActualNormalConnecting
open Filter Topology BiranII BinaryFrame Disk Branch CentralJets
open EPI.MovingZero EPI.Incidence.Image
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
attribute [local instance] Hartogs.over overClosed BinaryFrame.row_coherent
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
variable {A : MarkedRows v f s} {Q O : Fin 2 → K}
variable (A) (R : A.C.rows)
variable {q : SpecOf K ⟶ A.C.ideal.subscheme}
    (c : q.ker.IsEffectiveCartier)
    (u₀ : q ≫ A.C.ideal.subscheme ↘ Spec (.of K) = 𝟙 _)
attribute [local instance] openAlgebra globalSectionsBaseModule
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient

include u₀ in
/-- Before taking weighted jets we have the full Euler lower bound on
the symmetric power twisted by the line with one added point. -/
theorem MarkedRows.raw_lower (g : Nonnegative D) (a : 0 < P.a) (t : 0 < z) :
    let n := P.a.toNat - 1
    let w := order z.den z.num.toNat P.a.toNat P.b.toNat
    let L := withPole c ⊗ A.fastOn D
    P.a - jetLoss D P z + ((∑ i : Fin (n+1), w i : ℕ):ℤ) ≤
      (finrank K Γ(symPow R.E n ⊗ L.obj,⊤):ℤ) := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  obtain ⟨p⟩ := rational_trace A.meet.symm
  have e := Lattice.ruled A.i A.C Lattice.fast_nonneg A.genusF p.base R
    (withPole c ⊗ A.fastOn D) (P.a.toNat - 1)
  have b : Coble.norm fast = -9 := by decide +kernel
  rw [b,neg_neg,show 1-((2:ℕ):ℤ) = -1 by decide,← sub_eq_add_neg,
    A.degree_with_pole c u₀ g] at e
  have h := jet_balance (D:=D) a t 1
  dsimp only at h ⊢
  omega
end

section
/-! Independent directions after fixing the pole and the extension. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse
open EPI.ActualNormalConnecting
open Filter Topology BiranII BinaryFrame Disk Branch CentralJets
open EPI.MovingZero EPI.Incidence.Image
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
attribute [local instance] Hartogs.over overClosed BinaryFrame.row_coherent
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
variable {A : MarkedRows v f s} {Q O : Fin 2 → K}
variable (A) (R : A.C.rows)
variable {q : SpecOf K ⟶ A.C.ideal.subscheme}
    (c : q.ker.IsEffectiveCartier)
    (u₀ : q ≫ A.C.ideal.subscheme ↘ Spec (.of K) = 𝟙 _)
attribute [local instance] openAlgebra globalSectionsBaseModule
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
variable [Infinite K]

/-- A direction is chosen independently after the extension and the
pole. Work in any adapted affine chart with one equation for the mark. -/
def MarkedRows.generalPointTest (D : Div) (P : Powers) (z : ℚ) : Prop :=
  let L := withPole c ⊗ A.fastOn D
  let good := fun B : BinaryFrame.Chart R.i R.p L.obj =>
    (A.markAtThree.support : Set A.C.ideal.subscheme) ⊆ B.domain ∧
      SimpleIdeal K (A.markAtThree.ideal ⟨B.domain,B.affine⟩)
  (∃ B, good B) ∧ ∀ B, good B →
    TiltedJet.Exact (M:=conormalBundle A.C.cartier) (L:=L) K B A.markAtThree
      (order z.den z.num.toNat P.a.toNat P.b.toNat) (P.a.toNat-1) (P.a-jetLoss D P z)

include u₀ in
theorem MarkedRows.vary_direction (g : Nonnegative D) (a : 0 < P.a) (t : 0 < z)
    (j : z.den ≤ 3*z.num.toNat)
    (e : (finrank K (A.withPoint R c D P z):ℤ) = P.a-jetLoss D P z) :
    A.generalPointTest R c D P z := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  obtain ⟨p⟩ := rational_trace A.meet.symm
  constructor
  · exact supported_chart (M:=conormalBundle A.C.cartier) R.short
      (withPole c ⊗ A.fastOn D) A.C.ideal.subschemeι A.G.cartier p
  rintro B ⟨h,v⟩
  exact TiltedJet.sharp (M:=conormalBundle A.C.cartier) (L:=withPole c ⊗ A.fastOn D)
    R.short p B h v (mono_order _ _ _ _) (order_step j _ _)
    (A.raw_lower R c u₀ g a t) e.le
end

section
/-! The geometric rank in Lemma 8.1 on the original moving fast curve. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open EPI.FastChain.AddPoint EPI.FastChain.Pole
open EPI.FastChain (inner)
open EPI.Incidence.Coble.AlgebraicGerm
open BinaryFrame EPI.Mixed.Effective
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPIOneMarkedRees Hartogs ActualSecondGeometry CenterMeet
open EPI.PolynomialJet FastContacts EPI.Incidence.Image
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {Q : Fin 2 → Geometric K} {y : Input → PowerSeries K} {μ : Geometric K}
variable {V : Cover T (μ • s)} {W : Ten → Fin 2 → PowerSeries K}
variable {A : MarkedRows v f s}
open MarkedSlice IntegralSpecialization EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
open IsLocalRing

/-- The geometric conclusion of Lemma 8.1. First take a general pole,
then a general extension class with all its representatives, and finally
an independent general direction on the full third neighbourhood. -/
theorem MarkedRows.lemma_8_1 (n₀ : μ ≠ 0) (c : Classified V Q y W)
    (f₀ : FullPair (s:=s) (μ:=μ) Q V W) (hd : Nonnegative D)
    (a : 2 ≤ P.a) (b : 2 ≤ P.b) (e₀ : 2 ∣ P.a)
    (w : EPI.Mixed.Window D P z)
    (j : 4 ∣ Slots.long ((oldClass D).2 ∘ Slots.positions)) :
    let _ := A.integralF
    onCurveOpen (Geometric K) fun q => q (closedPoint (Geometric K)) ∉ A.markAtThree.support ∧
      ∃ u : q.ker.IsEffectiveCartier,
      GeneralRows (Geometric K) (conormalBundle A.C.cartier) (fun R =>
        MovingRow (Geometric K) (conormalBundle A.C.cartier) (A.markAtThree^3) q R ∧
        A.fastPrevious R D P z = 0 ∧
        (finrank (Geometric K) (A.withPoint R u D P z):ℤ) = P.a-jetLoss D P z ∧
        A.generalPointTest R u D P z) := by
  let _ := Deform.geometric_charZero K
  have hz : 0 < z := Rat.num_pos.mp (by have := window_step w; omega)
  let _ := A.integralF
  apply (MarkedRows.window_exact (A:=A) n₀ c f₀ hd a b e₀ w j).transfer
  rintro q hq ⟨s₀,u,r⟩
  refine ⟨s₀,u,r.mono ?_⟩
  rintro R ⟨g,h,e⟩
  exact ⟨g,h,e,A.vary_direction R u hq hd (by omega) hz (window_step w).le e⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
