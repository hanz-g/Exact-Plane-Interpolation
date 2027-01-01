import EPIPaperIActualOriginalFiniteSheetsSlow
import EPIPaperICommonApplicationMarkedRows
import EPIPaperIActualOriginalUniformTailExact
import EPIPaperIActualOriginalMiddleResiduals
import EPIPaperIActualOriginalMiddleSelectedModel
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

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
  {f s : Bin (Geometric K)} {P₀ : Fin 2 → Geometric K}
  {T₀ : FastContacts.Family e v f}

theorem actual_middle_local_target_budget (H : LocalModel e v f s P₀ T₀)
    {d m a c : ℤ} {z : ℚ} (p : EPI.Tail.Middle.residualTests d m a c)
    (hd : 67 ≤ (actualTailResidual d m a c).1)
    (r : EPI.Mixed.Contact (⟨a,c⟩ : Powers) z) :
    Target v (EPI.Mixed.residual ((d,fun _ => m):Div) ⟨a,c⟩)
      (fastNeed ((d,fun _ => m):Div) ⟨a,c⟩ z)
      (slowNeed ((d,fun _ => m):Div) ⟨a,c⟩ z)
      (pair (EPI.Mixed.residual ((d,fun _ => m):Div) ⟨a,c⟩) Cusp.slow)
      ≤ max 0 (TwoWeights.euler ((d,fun _ => m):Div)) := by
  have hR := actual_uniform_residual_eq d m r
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
  have hb := actual_original_middle_residuals H p
  unfold Target
  rw [← h0_eq hf,← h0_eq hs,hR,actual_tail_residual_slow_pair,hL,actual_tail_equal_euler]
  exact max_le hb.1 (by
    have h := hb.2
    unfold EPI.Tail.H at h
    omega)

theorem actual_original_middle_exact_of_local_pair
    (H : LocalModel e v f s P₀ T₀) (A : MarkedRows v f s)
    {d m : ℕ} {a c : ℤ} {z : ℚ}
    (r : EPI.Tail.Parameters d m a c z)
    (p : EPI.Tail.Middle.residualTests d m a c)
    (hD : 67 ≤ (actualTailResidual d m a c).1)
    (h : LocalPair A.X A.Y (((d:ℤ),fun _ => (m:ℤ)):Div) ⟨a,c⟩ z) :
    ∀ (L : Type*) [Field L] [CharZero L],
      BiranII.genericExact L (fun _ : Fin 10 => m) (d+1) := by

  let := EPI.Incidence.Coble.Deform.geometric_charZero K
  obtain ⟨l,⟨ds,top⟩,g⟩ := h
  have sl := actual_parameters_slow_data r
  have hfast : 0 ≤ fastNeed (((d:ℤ),fun _ => (m:ℤ)):Div) ⟨a,c⟩ z :=
    (actual_parameters_fast_bounds r).1
  have cop : IsRelPrime f s :=
    H.fast_prime.irreducible.isRelPrime_iff_not_dvd.mpr H.separate.1
  have ha : 0 < a.toNat := by have : 2 ≤ a := sl.contact.left; omega
  have hb : 0 < c.toNat := by have : 2 ≤ c := sl.contact.right; omega
  obtain ⟨w,df,rank⟩ := image_rank cop ha g
  rw [Int.toNat_of_nonneg hfast] at rank
  have hR := actual_uniform_residual_eq (d:ℤ) (m:ℤ) sl.contact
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
  have Z := B.trans (actual_middle_local_target_budget H p hD sl.contact)
  have att : attains A.X A.Y (fun _ : Ten => m) d :=
    plane_attains A.X A.Y (σ:=Equiv.refl Ten) rfl
      z.den_pos sl.contact.numerator.1 ha hb w l Z
  have cmp : CentralComparison A.X A.Y := central_on H
  intro L _ _
  exact (genericExact_iff_primeTest (K:=L) _ _).mpr (central_sharp cmp att).2


end
end EPI.Incidence.Coble.TwoWeights.Applications
