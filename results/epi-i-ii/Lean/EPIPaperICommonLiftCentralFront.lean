import EPIPaperICommonLiftPlanePoint

/-! Base change to a moving surface preserves the plane readout and all twists on the ordinary open -/

namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {d : ℕ}


open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open RadialChart (radius restrictRing RingOf)

open BlowBase EPI.ActualNormalConnecting
open Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open EPI.PolynomialJet
attribute [local instance] Hartogs.over
attribute [local instance 2100] Field.toCommRing

open EPI.ActualNormalConnecting.Realized
open CentralJets
open EPI.ExtRow
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
variable {K : Type u} [Field K] {v : Ten → K × K} {b : Ten → R × R}
  {A D₀ : Div} {F : Bin K} {w : TestRow A → K}

variable {S : MarkedFibre v b} {C : Realized K (strict v A)}

section
/-! Using the ambient power of X0 fixes the frame even when the strict system has no global sections -/
def frontPower (R : Type u) [CommRing R] (d : ℕ) : planeGrading R d :=
  ⟨MvPolynomial.X (0 : Fin 3)^d, MvPolynomial.isHomogeneous_X_pow _ _⟩

theorem frontPower_value (d : ℕ) :
    Hartogs.value (frontPower R d) = 1 := by
  change TauCeti.dehomogenize (0 : Fin 3) ((MvPolynomial.X 0 : MvPolynomial (Fin 3) R)^d) = 1
  simp

theorem frontPower_map (σ : R →+* K) (d : ℕ) :
    mapped σ (frontPower R d) = frontPower K d := by
  ext : 1
  change MvPolynomial.map σ (MvPolynomial.X (0 : Fin 3)^d) = MvPolynomial.X (0 : Fin 3)^d
  rw [map_pow,MvPolynomial.map_X]

variable {U : (Surface (coordinates b)).Opens}
  (q : U ≤ down (coordinates b) ⁻¹ᵁ face R 0)
  (t : U ≤ down (coordinates b) ⁻¹ᵁ outside (coordinates b))

theorem forget_front (h : Separated (coordinates b)) (a : Div) :
    (forget b a).app U ((ordinary h 0 q t).line a).section₀ =
      (Hartogs.upstairs (coordinates b) a.1.toNat).presheaf.map U.leTop.op
        (raised (coordinates b) (frontPower R a.1.toNat)) := by
  refine (ordinary_scale h q t a).trans ?_
  refine Eq.trans ?_ (front_value (down (coordinates b)) q (frontPower R a.1.toNat)).symm
  rw [frontPower_value,map_one,one_smul]

def MarkedFibre.frontLine (S : MarkedFibre v b) (a : Div) :
    LineFrame (strict v a) (S.g ⁻¹ᵁ U) :=
  ((((ordinary S.sep 0 q t).line a).onPreimage S.g).via (S.line a).symm)


theorem read_through_square {X Y : Scheme.{u}} (g : X ⟶ Y) {O : Y.Opens}
    {M N : Y.Modules} {H P : X.Modules} (i : M ⟶ N) (j : H ⟶ P)
    (k : H ≅ (pullback g).obj M) (e : (pullback g).obj N ≅ P)
    (sq : k.hom ≫ (pullback g).map i = j ≫ e.inv)
    (n : LineFrame M O) (s : Γ(N,⊤)) (p : Γ(P,⊤))
    (a : i.app O n.section₀ = N.presheaf.map O.leTop.op s)
    (b : e.hom.app ⊤ (pullTop g N s) = p) :
    j.app (g ⁻¹ᵁ O) ((n.onPreimage g).via k.symm).section₀ =
      P.presheaf.map (g ⁻¹ᵁ O).leTop.op p := by
  have eq : k.inv ≫ j = (pullback g).map i ≫ e.hom := by
    apply (cancel_epi k.hom).mp
    rw [Iso.hom_inv_id_assoc,← Category.assoc,sq,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have y := congrArg (fun f : (pullback g).obj M ⟶ P =>
    f.app (g ⁻¹ᵁ O) (g.pullbackSections M O n.section₀)) eq
  have z := g.pullbackSections_naturality M O i n.section₀
  rw [a,← g.pullbackSectionsLE_self N O,← restrict_pull g le_rfl s] at z
  exact y.trans ((congrArg (e.hom.app (g ⁻¹ᵁ O)) z).trans
    ((Hom.naturality_apply e.hom (g ⁻¹ᵁ O).leTop (pullTop g N s)).trans
      (congrArg (P.presheaf.map (g ⁻¹ᵁ O).leTop.op) b)))

theorem MarkedFibre.forget_frontLine (S : MarkedFibre v b) (a : Div) :
    (forget v a).app (S.g ⁻¹ᵁ U) (S.frontLine q t a).section₀ =
      (Hartogs.upstairs (coordinates v) a.1.toNat).presheaf.map (S.g ⁻¹ᵁ U).leTop.op
        (raised (coordinates v) (frontPower K a.1.toNat)) := by
  exact read_through_square S.g (forget b a) (forget v a) (S.line a)
    (raisedIso S.σ S.g S.plane a.1.toNat) (S.square a) ((ordinary S.sep 0 q t).line a)
    (raised (coordinates b) (frontPower R a.1.toNat)) _
    (forget_front q t S.sep a)
    ((mapped_raised S.σ S.g S.plane (frontPower R a.1.toNat)).trans
      (congrArg (raised (coordinates v)) (frontPower_map S.σ a.1.toNat)))
end

section
/-! On the front of the special fibre each lifted polynomial reads as its original affine function -/
theorem front_closed_under_change (σ : R →+* K) :
    face K 0 ≤ (planeMap σ) ⁻¹ᵁ face R 0 := by
  have e : front K ≫ planeMap σ = affineTest (MvPolynomial.map σ) :=
    PlaneBase.chart σ (0 : Fin 3)
  have a : (locus (front K)).val = face K 0 :=
    (front K).image_top_eq_opensRange.trans (front_range K)
  rw [← a]
  exact image_open (front K) (planeMap σ) (by
    rw [e]
    exact top_le_projectiveViaXZero_preimage (Spec.map (CommRingCat.ofHom _)))

theorem front_injective (k : ⊤ ≤ (front K) ⁻¹ᵁ face K 0) :
    Function.Injective (atOpen (front K) k) := by
  have a : (locus (front K)).val = face K 0 :=
    (front K).image_top_eq_opensRange.trans (front_range K)
  revert k
  rw [← a]
  intro _
  exact coord_injective (front K)

theorem planeRing_change (σ : R →+* K) (p : Bin R) :
    atOpen (planeMap σ) (front_closed_under_change σ) (planeRing R p) =
      planeRing K (MvPolynomial.map σ p) := by
  have e : front K ≫ planeMap σ = affineTest (MvPolynomial.map σ) :=
    PlaneBase.chart σ (0 : Fin 3)
  have h : ⊤ ≤ (front K) ⁻¹ᵁ face K 0 := top_le_xZeroParameterization_preimage K
  have g : ⊤ ≤ (front K ≫ planeMap σ) ⁻¹ᵁ face R 0 :=
    h.trans ((front K).preimage_mono (front_closed_under_change σ))
  have k : ⊤ ≤ affineTest (MvPolynomial.map σ) ⁻¹ᵁ face R 0 := e ▸ g
  apply front_injective h
  exact (at_comp (front K) (planeMap σ) h (front_closed_under_change σ) g _).trans
    ((at_same e g k _).trans ((test_value _ k p).trans (front_coeff _).symm))

abbrev centralProjection (C : Realized K (strict v A)) :=
  C.ideal.subschemeι ≫ down (coordinates v)

theorem MarkedFibre.project_eq (S : MarkedFibre v b) (C : Realized K (strict v A)) :
    S.projection C = centralProjection C ≫ planeMap S.σ := by
  unfold MarkedFibre.projection centralProjection Realized.through
  rw [Category.assoc,Category.assoc,S.plane]

variable (B : Front S C) {O : C.ideal.subscheme.Opens} (i : O ⟶ B.region.domain)
  (h : O ≤ centralProjection C ⁻¹ᵁ face K 0)

theorem Front.restricted_reading (p : Bin K) :
    baseMap i (B.reading p) = affineRing (centralProjection C) h p := by
  let g := i.le.trans B.on_plane
  have a : O ≤ (centralProjection C ≫ planeMap S.σ) ⁻¹ᵁ face R 0 :=
    h.trans ((centralProjection C).preimage_mono (front_closed_under_change S.σ))
  rw [B.reading_eq]
  refine (cut_after (S.projection C) B.on_plane i
    (planeRing R (MvPolynomial.map S.τ p))).trans ?_
  refine (at_same (S.project_eq C) g a _).trans ?_
  refine (at_comp (centralProjection C) (planeMap S.σ) h
    (front_closed_under_change S.σ) a _).symm.trans ?_
  rw [planeRing_change,lift_back S.σ S.τ S.retract]
  rfl

theorem Front.restricted_φ [IsIntegral (Surface (coordinates v))]
    (X : EquationData S C F w) (p : Bin K) :
    baseMap i (B.φ X (res F p)) = affineRing (centralProjection C) h p :=
  B.restricted_reading i h p
end

section
/-! Two reference sections that become the same ambient section agree before pulling back to the curve -/
section
variable {X Y : Scheme.{u}} {U V : X.Opens} {P Q W : Y.Opens}
  {M N : X.Modules} (i : M ⟶ N) [Mono i]

theorem agree_before_pull (j : Y ⟶ X) (f : LineFrame M U) (l : LineFrame M V)
    (a : P ≤ j ⁻¹ᵁ U) (b : Q ≤ j ⁻¹ᵁ V) (p : W ⟶ P) (q : W ⟶ Q)
    (s : Γ(N,⊤))
    (hf : i.app U f.section₀ = N.presheaf.map U.leTop.op s)
    (hl : i.app V l.section₀ = N.presheaf.map V.leTop.op s) :
    ((f.over j a).restrict p).section₀ = ((l.over j b).restrict q).section₀ := by
  let Z := U ⊓ V
  let u : Z ⟶ U := homOfLE inf_le_left
  let v : Z ⟶ V := homOfLE inf_le_right
  have k : W ≤ j ⁻¹ᵁ Z := le_inf (p.le.trans a) (q.le.trans b)
  have m : M.presheaf.map u.op f.section₀ = M.presheaf.map v.op l.section₀ := by
    apply mono_section i Z
    rw [Hom.naturality_apply,Hom.naturality_apply,hf,hl,global_cut,global_cut]
  rw [pull_restrict,pull_restrict]
  exact (j.pullbackSectionsLE_map M U W (p.le.trans a) u k f.section₀).symm.trans
    ((congrArg (j.pullbackSectionsLE M Z W k) m).trans
      (j.pullbackSectionsLE_map M V W (q.le.trans b) v k l.section₀))

end

variable (B : Front S C) {U : (Surface (coordinates v)).Opens}
  (q : U ≤ down (coordinates v) ⁻¹ᵁ face K 0)
  (t : U ≤ down (coordinates v) ⁻¹ᵁ outside (coordinates v))

def ordinaryOnCurve (i : Function.Injective v) (C : Realized K (strict v A))
    (a : Div) {P : C.ideal.subscheme.Opens} (h : P ≤ C.ideal.subschemeι ⁻¹ᵁ U) :=
  ((ordinary (separate i) 0 q t).line a).over C.ideal.subschemeι h

theorem Front.twist_on_overlap (i : Function.Injective v) (a : Div)
    {P W : C.ideal.subscheme.Opens} (h : P ≤ C.ideal.subschemeι ⁻¹ᵁ U)
    (p : W ⟶ P) (k : W ⟶ B.region.domain) :
    ((ordinaryOnCurve q t i C a h).restrict p).section₀ =
      ((S.twist C a B.panel B.region).restrict k).section₀ := by
  have := forget_mono v a
  exact agree_before_pull (forget v a) C.ideal.subschemeι
    ((ordinary (separate i) 0 q t).line a) (S.frontLine B.plane B.clean a)
    h B.region.inside p k (raised (coordinates v) (frontPower K a.1.toNat))
    (forget_front q t (separate i) a) (S.forget_frontLine B.plane B.clean a)
end

end
end EPI.Incidence.Coble.TwoWeights.Lift
