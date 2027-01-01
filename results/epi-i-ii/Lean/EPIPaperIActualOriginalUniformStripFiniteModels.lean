import EPIPaperIActualOriginalFiniteSameModelLocalPair
import EPIPaperIActualOriginalUniformSheetPoleExact
import EPIPaperIActualOriginalFiniteExponentFive

/-! Original uniform strip: select the certified pair and use only the actual finite same-model geometry. -/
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

theorem actual_original_uniform_strip_exact_of_models
    (H : LocalModel e v f s P₀ T₀) (A : MarkedRows v f s)
    {d m : ℕ} (h : 60000 ≤ m) (s₀ : EPI.Tail.Strip d m)
    (eM : A.SingleModel (((d:ℤ),fun _ => (m:ℤ)):Div))
    (g : ∀ {a c : ℤ} {z : ℚ}, EPI.Tail.Data d m a c →
      EPI.Tail.Proposal d m a c z → EPI.Period.Clean EPI.Incidence.Marked.w d m c →
      A.FastMatch (((d:ℤ),fun _ => (m:ℤ)):Div) ⟨a,c⟩ z) :
    ∀ (L : Type*) [Field L] [CharZero L],
      BiranII.genericExact L (fun _ : Fin 10 => m) (d+1) := by
  have hx : 5 ≤ (EPI.Mixed.numbers (((d:ℤ),fun _ => (m:ℤ)):Div)).x :=
    actual_equal_finite_x_ge_five (by omega : 8208 ≤ m) s₀
  have hm : (60000:ℤ) ≤ m := by exact_mod_cast h
  obtain ⟨a,c,z,p,r,hs,hc⟩ := actual_uniform_choice_clean s₀ hm
  exact actual_original_uniform_exact_of_local_pair H A p r
    (A.actual_finite_local_pair r.toParameters (Or.inl hs) hc hx eM (g p r hc))

end
end EPI.Incidence.Coble.TwoWeights.Applications
