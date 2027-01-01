import EPIPaperIActualOriginalFiniteSheetsSlow
import EPIPaperICommonApplicationMarkedRows
import EPIPaperIActualOriginalUniformTailExact
import EPI.VaryComplete

/-! Actual finite uniform mixed test via the same central polynomial row.
The native slow row determines its one physical residual image. The ordinary
fast test on that image suffices, without converting it into a native FastTest.
All degree and residual hypotheses are proved for the original uniform Data. -/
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
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
open EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image
open EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.ActualTail
open EPIShared.ActualAtSitesMatrix

theorem actual_uniform_residual_degree {d m a c : ℤ}
    (p : EPI.Tail.Data d m a c) :
    67 ≤ (actualTailResidual d m a c).1 := by
  have hd := (EPI.Tail.Class.frame d m a c).degree
  rw [← actual_tail_residual_class d m a c] at hd
  change (actualTailResidual d m a c).1 =
    5*EPI.Tail.ell d m a+EPI.Tail.s d m a c+3*EPI.Tail.κ d m a c at hd
  have hl := p.ell_bounds.1
  have hS := p.auxiliary.1
  have hk := p.k_bounds.1
  omega

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
  {f s : Bin (Geometric K)} {P₀ : Fin 2 → Geometric K}
  {T₀ : FastContacts.Family e v f}

theorem actual_uniform_local_target_budget (H : LocalModel e v f s P₀ T₀)
    {d m a c : ℤ} {z : ℚ} (p : EPI.Tail.Data d m a c)
    (r : EPI.Mixed.Contact (⟨a,c⟩ : Powers) z) :
    Target v (EPI.Mixed.residual ((d,fun _ => m):Div) ⟨a,c⟩)
      (fastNeed ((d,fun _ => m):Div) ⟨a,c⟩ z)
      (slowNeed ((d,fun _ => m):Div) ⟨a,c⟩ z)
      (pair (EPI.Mixed.residual ((d,fun _ => m):Div) ⟨a,c⟩) Cusp.slow)
      ≤ max 0 (TwoWeights.euler ((d,fun _ => m):Div)) := by
  have hR := actual_uniform_residual_eq d m r
  have hd := actual_uniform_residual_degree p
  have hf : 0 ≤ (EPI.Mixed.residual ((d,fun _ => m):Div) ⟨a,c⟩-Cusp.fast).1 := by
    rw [hR]
    change 0 ≤ (actualTailResidual d m a c).1-67
    omega
  have hs : 0 ≤ (EPI.Mixed.residual ((d,fun _ => m):Div) ⟨a,c⟩-Cusp.slow).1 := by
    rw [hR]
    change 0 ≤ (actualTailResidual d m a c).1-6
    omega
  have hL : fastNeed ((d,fun _ => m):Div) ⟨a,c⟩ z +
      slowNeed ((d,fun _ => m):Div) ⟨a,c⟩ z = EPI.Tail.δ d m a c := by
    rw [actual_uniform_fast_need,actual_uniform_slow_need,EPI.Tail.split]
  have hb := actual_original_uniform_residuals H p
  unfold Target
  rw [← h0_eq hf,← h0_eq hs,hR,actual_tail_residual_slow_pair,hL,actual_tail_equal_euler]
  exact max_le hb.1 (by
    have h := hb.2
    unfold EPI.Tail.H at h
    omega)

theorem actual_original_uniform_exact_of_local_pair
    (H : LocalModel e v f s P₀ T₀) (A : MarkedRows v f s)
    {d m : ℕ} {a c : ℤ} {z : ℚ}
    (p : EPI.Tail.Data d m a c) (r : EPI.Tail.Proposal d m a c z)
    (h : LocalPair A.X A.Y (((d:ℤ),fun _ => (m:ℤ)):Div) ⟨a,c⟩ z) :
    ∀ (L : Type*) [Field L] [CharZero L],
      BiranII.genericExact L (fun _ : Fin 10 => m) (d+1) := by

  let := EPI.Incidence.Coble.Deform.geometric_charZero K
  obtain ⟨l,⟨ds,top⟩,g⟩ := h
  obtain ⟨sl,fa⟩ := actual_uniform_rank_parameters r
  have cop : IsRelPrime f s :=
    H.fast_prime.irreducible.isRelPrime_iff_not_dvd.mpr H.separate.1
  have hA : 2 ≤ a := sl.contact.left
  have hB : 2 ≤ c := sl.contact.right
  have ha : 0 < a.toNat := by omega
  have hb : 0 < c.toNat := by omega
  obtain ⟨w,df,rank⟩ := image_rank cop ha g
  have hfast : 0 ≤ fastNeed (((d:ℤ),fun _ => (m:ℤ)):Div) ⟨a,c⟩ z := fa.loss.1
  rw [Int.toNat_of_nonneg hfast] at rank
  have hR := actual_uniform_residual_eq (d:ℤ) (m:ℤ) sl.contact
  have hD := actual_uniform_residual_degree p
  have dfdeg : Cusp.fast.1 ≤
      (EPI.Mixed.residual (((d:ℤ),fun _ => (m:ℤ)):Div) ⟨a,c⟩).1 := by
    rw [hR]
    exact hD
  have dsdeg : Cusp.slow.1 ≤
      (EPI.Mixed.residual (((d:ℤ),fun _ => (m:ℤ)):Div) ⟨a,c⟩).1 := by
    rw [hR]
    change 6 ≤ (actualTailResidual d m a c).1
    omega
  obtain ⟨_,_,_,_,t⟩ := H.charts (Fin.castLEEmb (by decide : 4 ≤ 10))
  have B := central_target A.X A.Y (((d:ℤ),fun _ => (m:ℤ)):Div)
    w l t H.fast_prime H.separate.1
    z.den_pos sl.contact.numerator.1 ha hb
    (T:=EPI.Mixed.residual (((d:ℤ),fun _ => (m:ℤ)):Div) ⟨a,c⟩)
    rfl dfdeg dsdeg df ds top rank
  have Z := B.trans (actual_uniform_local_target_budget H p sl.contact)
  have att : attains A.X A.Y (fun _ : Ten => m) d :=
    plane_attains A.X A.Y (σ:=Equiv.refl Ten) rfl
      z.den_pos sl.contact.numerator.1 ha hb w l Z
  have cmp : CentralComparison A.X A.Y := central_on H
  intro L _ _
  exact (genericExact_iff_primeTest (K:=L) _ _).mpr (central_sharp cmp att).2

theorem actual_original_uniform_exact_of_sheet_pole
    (H : LocalModel e v f s P₀ T₀) (A : MarkedRows v f s)
    {d m : ℕ} {a c : ℤ} {z : ℚ}
    (p : EPI.Tail.Data d m a c) (r : EPI.Tail.Proposal d m a c z)
    (hc : EPI.Period.Clean EPI.Incidence.Marked.w d m c)
    (h : SheetPole A.S A.X (((d:ℤ),fun _ => (m:ℤ)):Div) ⟨a,c⟩ z) :
    ∀ (L : Type*) [Field L] [CharZero L],
      BiranII.genericExact L (fun _ : Fin 10 => m) (d+1) := by
  let _ := A.integralS
  let _ := A.smoothS
  obtain ⟨N,k,g⟩ := h
  obtain ⟨sl,_⟩ := actual_uniform_rank_parameters r
  have cap : (c:ℝ) ≤ 0.095*(m:ℝ) := by
    simpa only [Int.cast_natCast] using actual_uniform_slow_cap p
  have hx : 0 ≤ (EPI.Mixed.numbers (((d:ℤ),fun _ => (m:ℤ)):Div)).x := by
    change 0 ≤ -pair (((d:ℤ),fun _ => (m:ℤ)):Div) Cusp.slow
    rw [actual_tail_equal_slow_pair,neg_neg]
    exact p.strip.x_nonneg
  have nonneg : Nonnegative (((d:ℤ),fun _ => (m:ℤ)):Div) :=
    ⟨Int.natCast_nonneg _,fun _ => Int.natCast_nonneg _⟩
  have sb := actual_finite_sheets_suffice N A.meet A.genusS
    (d:=(d:ℤ)) (m:=(m:ℤ)) (P:=⟨a,c⟩) (M₀:=(m:ℝ))
    rfl nonneg sl cap hx (Or.inl p.span) hc k
  exact actual_original_uniform_exact_of_local_pair H A p r
    ⟨_,read_jets A.S N sb,g⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
