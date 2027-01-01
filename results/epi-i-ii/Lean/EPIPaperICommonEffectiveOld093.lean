import EPIPaperICommonApplicationSingleRelativePole
import EPIPaperICommonEffectiveZeroPeriod093

/-! I, §10.1. Keep the label of the actual marked ruling and both specializations in the normalized frame. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar TopologicalSpace
variable {a : ℤ} {n : ℕ} {w : ℝ}



open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {F : Type u} [Field F] [CharZero F] {S : Type u} [Field S] [Algebra (LaurentSeries F) S]
attribute [local instance] discreteK discreteK'

attribute [local instance] laurentRank
open scoped Valued
open EPI.Elliptic.MarkedCubic
variable [IsAlgClosed F] [Algebra.IsAlgebraic (LaurentSeries F) S] [IsAlgClosed S]
open TauCeti
variable [Algebra K S]
open WeierstrassCurve
variable {R : Type*} [CommRing R] [IsDomain R]
open EPI.Incidence.Coble.FirstNormalNativeConductor
open EPI.CobleOppositeRuling

section
/-! Both labelled endpoints determine the normalized model on the original smoothing. -/
/-- Keep the actual node label even in degree zero. This allows the
same model to be used for the asymmetric tests in Appendix B. -/
def MarkedRows.FixedZero (D : Div) (σ : Fin 9 → Fin 9) : Prop :=
  ∃ c : A.zeroFrames D, c.Simple ∧
    ∃ (F : Type u) (_ : Field F) (_ : CharZero F) (_ : IsAlgClosed F)
      (S : Type u) (_ : Field S) (_ : Algebra (LaurentSeries F) S)
      (_ : Algebra.IsAlgebraic (LaurentSeries F) S) (_ : IsAlgClosed S)
      (q : (LaurentSeries F)ˣ) (u : Torus F D), u.label = σ ∧
      ‖(q:LaurentSeries F)‖ = ‖(EPI.Elliptic.parameter F).val‖^2 ∧
      c.Carries S 0 q (u.root^2) (unitMap (includePS F) u.line)

theorem MarkedRows.FixedZero.forget {A : MarkedRows v f s} {σ : Fin 9 → Fin 9}
    (w : A.FixedZero D σ) : A.ZeroModel D := by
  obtain ⟨c,d,F,f₀,f₁,f₂,S,s₀,s₁,s₂,s₃,q,u,_,k,t⟩ := w
  exact A.zero_order_two d k t

theorem MarkedRows.zero_bridge {c : A.zeroFrames D} (d : c.Simple)
    (δ : Fin 6 → PowerSeries F) (g : EPI.Elliptic.MarkedCubic.Axes (PowerSeries F))
    (l : g.lead.val = δ 5)
    (h : AtNode (g.change⁻¹ • curve δ)) (B : BridgeChart (g.change⁻¹ • curve δ) R)
    (m : c.PrimitiveModel S 0 ((algebraMap (LaurentSeries F) S) ∘ (includePS F) ∘ δ))
    (σ : Fin 9 → Fin 9) (b : Fld →+* F)
    (hP : OldPoint δ g (b (EPI.Elliptic.w ^ (-2:ℤ)) ^ 2) m.xP m.yP)
    (hT : OldMark δ g (b (EPI.Elliptic.scalar D 0 σ))⁻¹ m.other) :
    A.FixedZero D σ := by
  obtain ⟨q,hq,f,u,k,a,e,_,_⟩ := B.period h
  have x := read_original_point hq δ g a l e hP
  have y := read_original_mark hq δ g a l e hT
  obtain ⟨v,_,label,v₀,v₁⟩ := two_labels hq _ D σ b x y
  refine ⟨c,d,F,inferInstance,inferInstance,inferInstance,S,inferInstance,inferInstance,
    inferInstance,inferInstance,q,v,label,k,?_⟩
  refine ⟨inferInstance,hq,⟨m.toEquation hq
    (((g.thenChange f).map (includePS F)).map (algebraMap (LaurentSeries F) S)) ?_ ?_ v₀ v₁⟩⟩
  · exact congrArg (fun z => (algebraMap (LaurentSeries F) S) ((includePS F) z)) l
  · change (((g.thenChange f).change.map (includePS F)).map (algebraMap (LaurentSeries F) S)) • _ = _
    rw [map_variableChange,g.then_equation f (includePS F) _ δ e,map_curve,map_curve]
end

section
/-! Read the conductor ratios for the two marked points in the old ruling. -/
theorem MarkedRows.zero_old {c : A.zeroFrames D} (d : c.Simple)
    {δ : Fin 6 → PowerSeries F} (l : IsUnit (δ 5))
    {B : RawContacts δ R} (p : OldRuling B)
    (m : c.PrimitiveModel S 0 ((algebraMap (LaurentSeries F) S) ∘ (includePS F) ∘ δ))
    (σ : Fin 9 → Fin 9) (b : Fld →+* F) {z y : F}
    (u : z ≠ 0) (v' : y ≠ 0) (P : p.Section z m.xP m.yP) (Q : p.Marked y m.other)
    (a : z / p.origin = b (EPI.Elliptic.w ^ (-2:ℤ)) ^ 2)
    (r : p.origin / y = b (EPI.Elliptic.scalar D 0 σ)) :
    A.FixedZero D σ := by
  obtain ⟨h,⟨t⟩⟩ := B.normalize l
  have hP := p.point_of_section l u P
  have hQ := p.mark_of_section l v' Q
  rw [a] at hP
  have e : y / p.origin = (b (EPI.Elliptic.scalar D 0 σ))⁻¹ := by rw [← r,inv_div]
  rw [e] at hQ
  exact A.zero_bridge d δ (B.axes l) l.unit_spec h t m σ b hP hQ

theorem MarkedRows.zero_jets {c : A.zeroFrames D} (d : c.Simple)
    {δ : Fin 6 → PowerSeries F} (l : IsUnit (δ 5))
    {u x y : R} {p : OldJets (K := F) u x y} (r : p.Chart δ)
    (m : c.PrimitiveModel S 0 ((algebraMap (LaurentSeries F) S) ∘ (includePS F) ∘ δ))
    (b : Fld →+* F) {U V : BinaryForm F 1} {z t : F}
    (h : linearValue U z 1 = 0) (k : linearValue V t 1 = 0)
    (P : r.ruling.Section z m.xP m.yP) (Q : r.ruling.Marked t m.other)
    (poles : EPI.Elliptic.MarkedCubic.Matches b (EPI.Incidence.Coble.canonical-fast)
      (endTerm p.X) (endpoint U))
    (other : EPI.Elliptic.MarkedCubic.Matches b (D+(EPI.Mixed.numbers D).x • fast)
      (endpoint V) (endTerm p.X)) :
    A.FixedZero D EPI.Incidence.Coble.FirstNormalNativeConductor.actualOriginalFiniteMarkLabel := by
  have hU (i : Bool) := (poles.nonzero i).mp (p.horizontal i)
  have hV (i : Bool) := (other.nonzero i).mpr (p.horizontal i)
  rw [root_of_linear h (hU true)] at P
  rw [root_of_linear k (hV true)] at Q
  have oe : rootPoint (endTerm p.X) = r.ruling.origin := p.own_root
  refine A.zero_old d l r.ruling m actualOriginalFiniteMarkLabel b
    (root_nonzero hU) (root_nonzero hV) P Q ?_ ?_
  · rw [← oe,pole_ratio b p.horizontal hU poles,actual_original_native_period_value,
      map_zpow₀,show (-4 : ℤ) = (-2 : ℤ) * (2 : ℕ) by decide,zpow_mul,zpow_natCast]
  · rw [← oe,actual_original_native_signed_scalar_readback]
    simp only [mul_zero,sub_zero]
    exact ratio_of_old b _ (adjusted_data D).2.1 hV p.horizontal other
end

section
/-! The two specializations in the degree-zero atlas. -/
open Lift
variable [Algebra (LaurentSeries F) K] [Algebra.IsAlgebraic (LaurentSeries F) K]
    [IsAlgClosed K] {Y₀ : Scheme.{u}} {δ : Fin 6 → PowerSeries F}
    {u x y : R} {p : OldJets (K := F) u x y} (r : p.Chart δ)
    (q : A.G.ideal.subscheme ⟶ Y₀) (M₀ : InvertibleSheaf Y₀)
    (Z : Γ(M₀.obj,⊤)) (H : Γ((M₀.objTensorPow 2).obj,⊤)) (B : Γ((M₀.objTensorPow 3).obj,⊤))
    (π : Y₀ ⟶ Spec (.of (PowerSeries F)))
    (j₀ : (AlgebraicGeometry.Scheme.Modules.pullback q).obj M₀.obj ≅
      (conormalBundle A.G.cartier).obj)
    (O : SpecOf K ⟶ A.G.ideal.subscheme)
    (base : O ≫ (A.G.ideal.subscheme ↘ Spec (.of K)) = 𝟙 _)
    (P₀ : RationalSection K (traceIdeal A.G A.C.ideal)) {J : A.G.ideal.subscheme.IdealSheafData}
    (Q₀ : RationalSection K J)
    {τ : Γ((scalarLine A.traceLine (conormalBundle A.G.cartier) (A.zeroTwist D)
      1 1).obj,⊤)}

include j₀ base in

theorem MarkedRows.zero_original
    (pos : Nonnegative D)
    {c : A.zeroFrames D} (d : c.Simple) (l : IsUnit (δ 5))
    (b : Fld →+* F) {U V : BinaryForm F 1} {ξ η : F}
    (h : linearValue U ξ 1 = 0) (k : linearValue V η 1 = 0)
    (poles : EPI.Elliptic.MarkedCubic.Matches b (EPI.Incidence.Coble.canonical-fast)
      (endTerm p.X) (endpoint U))
    (other : EPI.Elliptic.MarkedCubic.Matches b (D+(EPI.Mixed.numbers D).x • fast)
      (endpoint V) (endTerm p.X))
    (str : q ≫ π = (A.G.ideal.subscheme ↘ Spec (.of K)) ≫
      Spec.map (CommRingCat.ofHom (genericScalars F K)))
    (hz : (O ≫ q) (IsLocalRing.closedPoint K) ∉ M₀.obj.nonvanishingLocus Z)
    (ha : (O ≫ q) (IsLocalRing.closedPoint K) ∈ (M₀.objTensorPow 2).obj.nonvanishingLocus H)
    (hd : (O ≫ q) (IsLocalRing.closedPoint K) ∈ (M₀.objTensorPow 3).obj.nonvanishingLocus B)
    (nu : q.pullbackSections M₀.obj ⊤ Z ≠ 0)
    (eq : PoleRelation M₀ Z H B π δ)
    (sP : OldSpecialization q r.ruling (poleNet M₀ Z H B) P₀ ξ)
    (sQ : OldSpecialization q r.ruling (poleNet M₀ Z H B) Q₀ η)
    (nt : τ ≠ 0)
    (zero : Q₀.x (IsLocalRing.closedPoint K) ∉
      (scalarLine A.traceLine (conormalBundle A.G.cartier) (A.zeroTwist D)
        1 1).obj.nonvanishingLocus τ) :
    A.FixedZero D EPI.Incidence.Coble.FirstNormalNativeConductor.actualOriginalFiniteMarkLabel := by
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  have t := A.trace_degrees
  have hl : (A.zeroTwist D).eulerDegree K = -((0:ℕ):ℤ) := by simpa using A.zero_degree pos
  obtain ⟨nz,sep,_⟩ := p.pole_separated b h poles
  have hV (i : Bool) := (other.nonzero i).mpr (p.horizontal i)
  have nz' : η ≠ 0 := (root_of_linear k (hV true)).symm ▸ root_nonzero hV
  obtain ⟨m,s₁,s₂⟩ := c.original_marked (n:=0) q M₀ Z H B r.ruling P₀ Q₀ A.genusS t.2 t.1 hl
    j₀ O base π l nz sep nz' str hz ha hd nu eq sP sQ nt zero
  exact A.zero_jets d l r m b h k s₁ s₂ poles other
end

section
/-! Work directly with the pole and the original marked sections. -/
open Lift
variable [Algebra (LaurentSeries F) K] [Algebra.IsAlgebraic (LaurentSeries F) K]
    [IsAlgClosed K] {Y₀ : Scheme.{u}}
    {M₀ : InvertibleSheaf Y₀} {π : Y₀ ⟶ Spec (.of (PowerSeries F))}
    {A} (L : A.RelativePole M₀ π)
    {u x y : R} {p : OldJets (K := F) u x y} (r : p.Chart L.δ)
    (P₀ : RationalSection K (traceIdeal A.G A.C.ideal)) {J : A.G.ideal.subscheme.IdealSheafData}
    (Q₀ : RationalSection K J)
    {τ : Γ((scalarLine A.traceLine (conormalBundle A.G.cartier) (A.zeroTwist D)
      1 1).obj,⊤)}

theorem MarkedRows.RelativePole.zero_model
    (pos : Nonnegative D)
    {c : A.zeroFrames D} (d : c.Simple)
    (b : Fld →+* F) {U V : BinaryForm F 1} {ξ η : F}
    (h : linearValue U ξ 1 = 0) (k : linearValue V η 1 = 0)
    (poles : EPI.Elliptic.MarkedCubic.Matches b (EPI.Incidence.Coble.canonical-fast)
      (endTerm p.X) (endpoint U))
    (other : EPI.Elliptic.MarkedCubic.Matches b (D+(EPI.Mixed.numbers D).x • fast)
      (endpoint V) (endTerm p.X))
    (sP : OldSpecialization L.q r.ruling (poleNet M₀ L.z L.x L.y) P₀ ξ)
    (sQ : OldSpecialization L.q r.ruling (poleNet M₀ L.z L.x L.y) Q₀ η)
    (nt : τ ≠ 0)
    (zero : Q₀.x (IsLocalRing.closedPoint K) ∉
      (scalarLine A.traceLine (conormalBundle A.G.cartier) (A.zeroTwist D)
        1 1).obj.nonvanishingLocus τ) :
    A.FixedZero D EPI.Incidence.Coble.FirstNormalNativeConductor.actualOriginalFiniteMarkLabel := by
  obtain ⟨o,w,base⟩ := L.lift
  apply A.zero_original r L.q M₀ L.z L.x L.y π L.iso o base P₀ Q₀
    pos d L.unit b h k poles other L.square.w _ _ _ L.nz L.relation sP sQ nt zero
  · rw [w]
    exact L.hz
  · rw [w]
    exact L.hx
  · rw [w]
    exact L.hy
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
