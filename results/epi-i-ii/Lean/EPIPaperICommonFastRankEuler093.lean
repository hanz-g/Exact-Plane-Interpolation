import EPIPaperICommonWindowAutomaticHypotheses

/-! I, §§6 and 8. Euler lower bounds for every extension and equality after adding a point. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Finset Module
universe u
variable {D : Div} {P : Powers} {z : ℚ}

section
/-! The three jet Euler characteristics of Sections 6 and 8. -/
/-- This reindexing only uses positivity. It is valid on a wall where
one of the floors in the jet prescription jumps. -/
theorem reverse_cost (t : 0 < z) :
    (∑ i ∈ range P.a.toNat, (order z.den z.num.toNat P.a.toNat P.b.toNat i:ℤ)) =
      ∑ i ∈ range P.a.toNat, (lengths P.b.toNat z i:ℤ) := by
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i h => ?_
  have u := mem_range.mp h
  have y : (z.num.toNat:ℝ)/z.den = (z:ℝ) := by
    rw [Rat.cast_def,← Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_pos.mpr t).le]
  unfold lengths
  rw [← y,one_div_div,div_mul_eq_mul_div,
    show (z.den:ℝ)*(i+1) = ((z.den*(i+1):ℕ):ℝ) by push_cast; rfl,
    Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_div,Int.toNat_sub]
  unfold order
  rw [show P.a.toNat - (P.a.toNat-1-i) = i+1 by omega]

theorem jet_balance (a : 0 < P.a) (t : 0 < z) (d : ℤ) :
    let n := P.a.toNat-1
    let j := order z.den z.num.toNat P.a.toNat P.b.toNat
    (n+1:ℤ)*((n:ℤ)*9+2*(pair D fast+d-1)) -
      2*((∑ i : Fin (n+1), j i : ℕ):ℤ) =
      2*(P.a*d-jetLoss D P z) := by
  dsimp only
  rw [Fin.sum_univ_eq_sum_range,show P.a.toNat-1+1=P.a.toNat by omega,
    Nat.cast_sum,reverse_cost t,jetLoss,show ((P.a.toNat-1:ℕ):ℤ) = P.a-1 by omega]
  linarith only [loss_fast D P.a (∑ i ∈ range P.a.toNat, (lengths P.b.toNat z i:ℤ))]

theorem last_balance (b : 0 ≤ P.b) (t : 0 < z) :
    let j := order z.den z.num.toNat P.a.toNat P.b.toNat
    (P.a+1)*(P.a*9+2*(pair D fast-1)) -
      2*((∑ i : Fin (P.a.toNat+1), j i : ℕ):ℤ) =
      2*((pair D fast+9*P.a-P.b-1)-jetLoss D P z) := by
  dsimp only
  rw [Fin.sum_univ_eq_sum_range,sum_range_succ,Nat.cast_add,Nat.cast_sum,
    reverse_cost t,jetLoss,show order z.den z.num.toNat P.a.toNat P.b.toNat P.a.toNat =
      P.b.toNat by simp [order],Int.toNat_of_nonneg b]
  linarith only [loss_fast D P.a (∑ i ∈ range P.a.toNat, (lengths P.b.toNat z i:ℤ))]
end

section
/-! Euler lower bounds on every extension of the chosen fast curve. -/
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

/-- Lower bound on the marked fast curve itself, on every extension.
The quotient orders and the twist are independent. -/
theorem MarkedRows.lower_sections (L : InvertibleSheaf A.C.ideal.subscheme)
    (j : ℕ → ℕ) (k : Monotone j) (n : ℕ) :
    (n+1:ℤ)*((n:ℤ)*9+2*(L.eulerDegree K-1)) - 2*((∑ i : Fin (n+1), j i : ℕ):ℤ) ≤
      2*(finrank K (BinaryFrame.sections K R.i R.p A.markAtThree j n L.obj):ℤ) := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  obtain ⟨p⟩ := rational_trace A.meet.symm
  have w := Lattice.ruled A.i A.C Lattice.fast_nonneg A.genusF p.base R L n
  have t := Int.ofNat_le.mpr (trace_cost (M:=conormalBundle A.C.cartier) R.short L
    A.C.ideal.subschemeι A.G.cartier p k n)
  have d : Coble.norm fast = -9 := by decide +kernel
  rw [d,neg_neg,show 1-((2:ℕ):ℤ) = -1 by decide,← sub_eq_add_neg] at w
  rw [Nat.cast_add] at t
  exact (sub_le_iff_le_add.mpr (w.trans ((mul_le_mul_of_nonneg_left t
    (by decide : (0:ℤ) ≤ 2)).trans_eq (mul_add _ _ _))))

theorem MarkedRows.previous_lower (a : 0 < P.a) (t : 0 < z)
    (L : InvertibleSheaf A.C.ideal.subscheme) (d : ℤ) (e : L.eulerDegree K = pair D fast + d) :
    P.a*d - jetLoss D P z ≤
      (finrank K (BinaryFrame.sections K R.i R.p A.markAtThree
        (order z.den z.num.toNat P.a.toNat P.b.toNat) (P.a.toNat-1) L.obj):ℤ) := by
  have w := A.lower_sections R L _ (mono_order z.num.toNat z.den P.a.toNat P.b.toNat) (P.a.toNat-1)
  rw [e,jet_balance a t d] at w
  omega

theorem MarkedRows.top_lower (h : Nonnegative D) (a : 0 ≤ P.a) (b : 0 ≤ P.b) (t : 0 < z) :
    pair D fast+9*P.a-P.b-1-jetLoss D P z ≤
      (profileSize A.i A.C A.G D R z.den z.num.toNat P.a.toNat P.b.toNat P.a.toNat:ℤ) := by
  let _ := A.integralF
  have e := Lattice.degree_marked A.i A.C Lattice.fast_nonneg h
  have w := A.lower_sections R (onCurve A.C (markedLine (separate A.i) D))
    _ (mono_order z.num.toNat z.den P.a.toNat P.b.toNat) P.a.toNat
  rw [e,Int.toNat_of_nonneg a,last_balance b t] at w
  exact le_of_mul_le_mul_left w (by decide : (0:ℤ) < 2)
end

section
/-! Equality after adding any rational point on the given genus two curve. -/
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

include u₀ in
theorem MarkedRows.degree_with_pole (h : Nonnegative D) :
    (withPole c ⊗ A.fastOn D).eulerDegree K = pair D fast + 1 := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  let _ := TauCeti.AlgebraicGeometry.relativeDimensionLE_of_smoothOfRelativeDimension 1
    (A.C.ideal.subscheme ↘ Spec (.of K))
  let _ : FiniteDimensional K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial A.C.ideal.subscheme).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  let _ : FiniteDimensional K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial A.C.ideal.subscheme).obj 1) := A.genusF.1
  obtain ⟨C,d⟩ : ∃ C : q.ker.IsEffectiveCartier, C.toInvertibleSheaf.eulerDegree K = -1 := by
    simpa only [pow_one,Nat.cast_one] using point_power_degree q u₀ 1
  have l := Lattice.degree_marked A.i A.C Lattice.fast_nonneg h
  refine (InvertibleSheaf.eulerDegree_congr K
    (L := withPole c ⊗ A.fastOn D)
    (M := (withPole c).tensorProduct (A.fastOn D))
    ((withPole c).tensorProductObjIso (A.fastOn D)).symm).trans ?_
  rw [InvertibleSheaf.eulerDegree_tensorProduct,withPole,degree_dual,
    show c = C from Subsingleton.elim _ _,d,neg_neg,add_comm]
  exact congrArg (· + 1) l

abbrev MarkedRows.withPoint (D : Div) (P : Powers) (z : ℚ) :=
  actualSaturatedWeightedSections (K:=K) R.i R.p A.markAtThree
    (order z.den z.num.toNat P.a.toNat P.b.toNat) (P.a.toNat-1)
    ((withPole c).obj ⊗ (A.fastOn D).obj)

include u₀ in
theorem MarkedRows.point_lower (h : Nonnegative D) (a : 0 < P.a) (t : 0 < z) :
    P.a - jetLoss D P z ≤ (finrank K (A.withPoint R c D P z):ℤ) := by
  have u := A.previous_lower R a t _ 1 (A.degree_with_pole c u₀ h)
  rw [mul_one] at u
  exact u

include u₀ in
/-- The one-sided rank test is sharp on every row that passes it. -/
theorem MarkedRows.point_eq (h : Nonnegative D) (a : 0 < P.a) (t : 0 < z)
    (g : finrank K (A.withPoint R c D P z) + (jetLoss D P z).toNat ≤ P.a.toNat) :
    (finrank K (A.withPoint R c D P z):ℤ) = P.a - jetLoss D P z :=
  le_antisymm (by omega) (A.point_lower R c u₀ h a t)
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
