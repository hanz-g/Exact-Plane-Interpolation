import EPIPaperICommonFastRankZariski093

/-! I, §§6, 8. Both ranks and a moving zero on the original general fibre. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Finset Module
universe u
variable {D : Div} {P : Powers} {z : ℚ}

section
/-! A common dense open with both equalities and the full moving-zero conclusions. -/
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
open LineExtension TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.SectionCurve
attribute [local instance] cohomologyBaseModule
attribute [local instance 2100] AffineParameters.zariski
open BinaryFrame.Presented
open IsLocalRing
variable [IsAlgClosed K] [CharZero K] (A)
    {q : SpecOf K ⟶ A.C.ideal.subscheme}

/-- At a single rational point the two examples may be unrelated. The
output uses one open set of actual extensions for both ranks and
the moving-zero conditions. -/
theorem MarkedRows.both_open (g : Nonnegative D) (a : 0 < P.a) (t : 0 < z)
    (j : z.den ≤ 3*z.num.toNat) (hq : q ≫ A.C.ideal.subscheme ↘ Spec (.of K) = 𝟙 _)
    (c : q.ker.IsEffectiveCartier)
    (h : GeneralExtension K (conormalBundle A.C.cartier) (A.markAtThree^3) q)
    (m : (conormalBundle A.C.cartier).eulerDegree K = 9)
    (y : A.firstAux D P z)
    (p : poleBound K (conormalBundle A.C.cartier) A.markAtThree
      (order z.den z.num.toNat P.a.toNat P.b.toNat) P.a.toNat
        (withPole c ⊗ A.fastOn D) (jetLoss D P z).toNat) :
    GeneralRows K (conormalBundle A.C.cartier) (fun R =>
      MovingRow K (conormalBundle A.C.cartier) (A.markAtThree^3) q R ∧
      A.fastPrevious R D P z = 0 ∧
      (finrank K (A.withPoint R c D P z):ℤ) = P.a-jetLoss D P z) := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  obtain ⟨x⟩ := rational_trace A.meet.symm
  let w := order z.den z.num.toNat P.a.toNat P.b.toNat
  have k : Monotone w := mono_order _ _ _ _
  have u : ∀ i, w (i+1) ≤ w i + 3 := order_step j _ _
  have e : A.markAtThree = x.x.ker := x.cut
  have first : ∃ S : A.C.rows, BinaryFrame.weighted S.i S.p A.markAtThree
      w (P.a.toNat-1) (A.fastOn D).obj = ⊥ := by
    unfold MarkedRows.firstAux at y
    rw [e] at y ⊢
    exact (anyBound.zero K _ x.base A.genusF m k u _ _).mp y
  let B := fun n : ℕ => n + (jetLoss D P z).toNat ≤ P.a.toNat
  have l : Antitone B := by
    intro x y r
    unfold B
    exact fun t => (Nat.add_le_add_right r _).trans t
  have second : ∃ S : A.C.rows, B (weightedDim K (conormalBundle A.C.cartier)
      A.markAtThree (withPole c ⊗ A.fastOn D) w (P.a.toNat-1) S) := by
    rw [e] at p ⊢
    exact (poleBound.iff K _ x.base A.genusF m k u _ _ _).mp p
  have f₀ := generally_vanish h hq A.genusF m _ _ _ _ k first
  have f₁ := generally_bounded h hq A.genusF m _ _ _ _ k B l second
  apply ((generally_moving h).and (f₀.and f₁)).mono
  rintro R ⟨b,y₀,y₁⟩
  have z₀ := (weighted_zero (M:=conormalBundle A.C.cartier) K A.markAtThree (A.fastOn D) w
    (P.a.toNat-1) R).mpr y₀
  exact ⟨b,z₀,A.point_eq R c hq g a t y₁⟩
end

section
/-! The moving zero and the two sharp ranks over a nonempty open of points. -/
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
open LineExtension TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.SectionCurve
attribute [local instance] cohomologyBaseModule
attribute [local instance 2100] AffineParameters.zariski
open BinaryFrame.Presented
open IsLocalRing
variable [IsAlgClosed K] [CharZero K] (A)
    {q : SpecOf K ⟶ A.C.ideal.subscheme}

/-- Lemma 6.2 for the original marked curve, with a dense Zariski
open of extension classes in all systems of linear coordinates. -/
theorem MarkedRows.moving_6_2 (c : Crossing.One v 67 f 6 s O)
    (k : SamePair v f s) :
    let _ := A.integralF
    onCurveOpen K fun q => q (closedPoint K) ∉ A.markAtThree.support ∧
      GeneralRows K (conormalBundle A.C.cartier)
        (MovingRow K (conormalBundle A.C.cartier) (A.markAtThree^3) q) := by
  let _ := A.integralF
  exact (A.dense_extensions c k).transfer (fun _ _ h => ⟨h.1,generally_moving h.2⟩)

/-- Both ranks on the actual genus two curve, using only the two given
examples, not a rank assumption for general auxiliary data. -/
theorem MarkedRows.open_pair (c : Crossing.One v 67 f 6 s O)
    (k : SamePair v f s) (g : Nonnegative D) (a : 0 < P.a) (t : 0 < z)
    (j : z.den ≤ 3*z.num.toNat) (x : A.firstAux D P z)
    (y : A.onePole D P z (jetLoss D P z).toNat) :
    let _ := A.integralF
    onCurveOpen K fun q => q (closedPoint K) ∉ A.markAtThree.support ∧
      ∃ u : q.ker.IsEffectiveCartier, GeneralRows K (conormalBundle A.C.cartier) (fun R =>
        MovingRow K (conormalBundle A.C.cartier) (A.markAtThree^3) q R ∧
        A.fastPrevious R D P z = 0 ∧
        (finrank K (A.withPoint R u D P z):ℤ) = P.a-jetLoss D P z) := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  obtain ⟨⟨w⟩,m⟩ := A.fast_line_data c k
  obtain ⟨p,d,r,l⟩ := y
  have b := poleBound.one (M:=conormalBundle A.C.cartier) K A.markAtThree p r d w
    A.genusF (A.fastOn D) (mono_order _ _ _ _) P.a.toNat _ l
  apply ((A.dense_extensions c k).and b).transfer
  rintro q hq ⟨⟨s₀,h⟩,v₀⟩
  obtain ⟨H,_⟩ : ∃ C : q.ker.IsEffectiveCartier, C.toInvertibleSheaf.eulerDegree K = -1 := by
    simpa only [pow_one,Nat.cast_one] using point_power_degree q hq 1
  exact ⟨s₀,H,A.both_open g a t j hq H h m x (v₀ H)⟩
end

section
/-! Both exact ranks on the actual moving degree-67 curve with its marked point. -/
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

/-- The moving zero and the two ranks throughout the window in Section 6.
The extra hypotheses on e_f and the degree are consequences. -/
theorem MarkedRows.window_exact (n₀ : μ ≠ 0) (c : Classified V Q y W)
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
        (finrank (Geometric K) (A.withPoint R u D P z):ℤ) = P.a-jetLoss D P z) := by
  let _ := Deform.geometric_charZero K
  have hz : 0 < z := Rat.num_pos.mp (by have := window_step w; omega)
  obtain ⟨x,y⟩ := MarkedRows.window_bounds (A:=A) n₀ c f₀ hd a b e₀ w j
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,_,_,p,_⟩ := f₀
  exact A.open_pair r p.pair hd (by omega) hz (window_step w).le x y
end

section
/-! A single marked smoothing works throughout the printed fast window. -/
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
open EPI.Directional EPI.Elliptic.MarkedCubic ValuedArc
attribute [local instance] baseLaurent geometricAlgebraic

/-- One and the same original model works for all numerical data.
The open at the moving point and the open of extensions are chosen
after the data, as permitted in the paper. -/
theorem original_window (e : FieldOfDefinition →+* K) :
    ∃ v f s Q T, LocalModel e v f s Q T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V Q y W ∧ AlgebraicMarking e v y W ∧ FullPair (s:=s) (μ:=μ) Q V W ∧
        ∃ A : MarkedRows v f s, A.ellipticStatement ∧ A.slowMatches ∧ A.fixedFast ∧
          ∀ (D : Div) (P : Powers) (z : ℚ), Nonnegative D →
          2 ≤ P.a → 2 ≤ P.b → 2 ∣ P.a → EPI.Mixed.Window D P z →
          4 ∣ Slots.long ((oldClass D).2 ∘ Slots.positions) →
          let _ := A.integralF
          onCurveOpen (Geometric K) fun q =>
            q (closedPoint (Geometric K)) ∉ A.markAtThree.support ∧
            ∃ u : q.ker.IsEffectiveCartier,
            GeneralRows (Geometric K) (conormalBundle A.C.cartier) (fun R =>
              MovingRow (Geometric K) (conormalBundle A.C.cartier) (A.markAtThree^3) q R ∧
              A.fastPrevious R D P z = 0 ∧
              (finrank (Geometric K) (A.withPoint R u D P z):ℤ) = P.a-jetLoss D P z) := by
  obtain ⟨v,f,s,Q,T,H,μ,n,V,y,W,c,t,h,A,l,m,d,_⟩ := central_marked_rows e
  refine ⟨v,f,s,Q,T,H,μ,n,V,y,W,c,t,h,A,l,m,d,?_⟩
  exact fun _ _ _ => MarkedRows.window_exact n c h
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
