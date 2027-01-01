import EPIPaperISexticOriginalCobleDVRSecondActualEulerAllLaurentModelUnits
import EPIPaperISexticOriginalCobleWNamedBidegreeDegreeSectionFrames
import EPIActualNativeExplicitScalarTopIso
import EPIActualAffineSpecReadGlobalCoefficient
import EPIActualSpecOpenFactorCoefficient
import EPIActualAffineRefinementCoefficientNaturality

/-! The actual pure named W line sections, independently of extending
Hom. The coordinate read is K-linear restriction to each original
polynomial cell; injectivity is on the original integral W. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open OriginalWNativeHomGeometry EPI.SchemeNativeCoverFrameCocycle
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.ActualNativeDenseFrame
open EPI.ActualNativeExplicitScalarTop EPI.ActualAffineOpenSpecRingRead
open EPI.ActualSpecOpenFactorCoefficient EPI.ActualAffineRefinementCoefficientNaturality
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev a := originalCobleSecondWToK K (v K)
private abbrev kW := originalActualGlobalFieldScalar K (a K)
private abbrev B := (K[X])[X]
private abbrev C₀ (p : Cell.{u}) := C K (v K) (z K) p
private abbrev E (p : Cell.{u}) := originalActualEulerSeamCellChart K p.1.down p.2.down
private abbrev b (p : Cell.{u}) := originalCobleDVRSecondActualEulerPolynomialCell K p.1.down p.2.down
private abbrev M (h : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K (v K) (z K) h q
private abbrev F (h : ℤ) (q : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K (v K) (z K) h q

abbrev originalActualWNamedHZeroModule (h : ℤ) (q : ℕ) : Module K Γ(M K h q,⊤) :=
  actualNativeTopModule (kW K) (M K h q)

def originalActualWNamedCellRingRead (p : Cell.{u}) : Γ(W₀ K,C₀ K p) ≃+* B K := by
  let e := E K p
  let _ : IsIso e.inv.appTop := inferInstanceAs (IsIso (Scheme.Γ.map e.inv.op))
  exact (asIso ((C₀ K p).topIso.inv ≫ e.inv.appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of (B K))).hom)).commRingCatIsoToRingEquiv

theorem original_actual_W_named_cell_ring_read_eq (p : Cell.{u}) (r : Γ(W₀ K,C₀ K p)) :
    originalActualWNamedCellRingRead K p r =
      actualRefinementCoefficient (C₀ K p) (E K p).inv r := rfl

theorem original_actual_W_named_cell_ring_read_scalar (p : Cell.{u}) (c : K) :
    originalActualWNamedCellRingRead K p ((W₀ K).presheaf.map (C₀ K p).leTop.op (kW K c))=
      algebraMap K (B K) c := by
  let U := C₀ K p
  let j := b K p
  let e := E K p
  let hU : j.opensRange=U := original_actual_Euler_seam_cell_range K p.1.down p.2.down
  let hTop : (⊤ : (Spec (CommRingCat.of (B K))).Opens) ≤ j⁻¹ᵁ U := by
    rw [← hU]
    exact j.preimage_opensRange.ge
  let r := (W₀ K).presheaf.map U.leTop.op (kW K c)
  have H : e.inv≫U.ι=Spec.map (𝟙 (CommRingCat.of (B K)))≫j :=
    (original_actual_Euler_seam_CellChart_over_W K p.1.down p.2.down).trans
      ((congrArg (·≫j) (Spec.map_id (CommRingCat.of (B K)))).trans (Category.id_comp j)).symm
  exact (original_actual_W_named_cell_ring_read_eq K p r).trans
    ((actual_Spec_open_factor_coefficient U j (𝟙 (CommRingCat.of (B K))) e.inv hTop H r).trans
      ((actual_affine_open_Spec_read_apply j U hU hTop r).symm.trans
        (actual_affine_Spec_read_global_pulled_coefficient j (a K) U hU hTop
          (CommRingCat.ofHom (algebraMap K (B K)))
          (originalCobleDVRSecondActualEulerPolynomialCell_over_K K p.1.down p.2.down) c)))

def originalActualWNamedLocalCoefficient (h : ℤ) (q : ℕ) (p : Cell.{u})
    (s : Γ(M K h q,C₀ K p)) : Γ(W₀ K,C₀ K p) :=
  ((F K h q).linearEquiv p (C₀ K p) le_rfl).symm s

theorem original_actual_W_named_local_coefficient_value (h : ℤ) (q : ℕ) (p : Cell.{u})
    (s : Γ(M K h q,C₀ K p)) :
    originalActualWNamedLocalCoefficient K h q p s • (F K h q).on p (C₀ K p) le_rfl=s :=
  ((F K h q).linearEquiv p (C₀ K p) le_rfl).apply_symm_apply s

def originalActualWNamedGlobalCellCoefficient (h : ℤ) (q : ℕ) (p : Cell.{u})
    (s : Γ(M K h q,⊤)) : Γ(W₀ K,C₀ K p) :=
  originalActualWNamedLocalCoefficient K h q p ((M K h q).presheaf.map (C₀ K p).leTop.op s)

def originalActualWNamedHZeroCellCoordinate (h : ℤ) (q : ℕ) (p : Cell.{u}) :
    letI := originalActualWNamedHZeroModule K h q
    Γ(M K h q,⊤) →ₗ[K] B K := by
  let _ := originalActualWNamedHZeroModule K h q
  let r := (M K h q).presheaf.map (C₀ K p).leTop.op
  let e := ((F K h q).linearEquiv p (C₀ K p) le_rfl).symm
  let g := originalActualWNamedCellRingRead K p
  refine {toFun := fun s => g (e (r s)), map_add' := ?_, map_smul' := ?_}
  · intro s t
    change g (e (r (s+t)))=g (e (r s))+g (e (r t))
    rw [map_add,map_add,map_add]
  · intro c s
    change g (e (r (kW K c • s)))=c • g (e (r s))
    have H := (M K h q).map_smul (C₀ K p).leTop (kW K c) s
    rw [H,e.map_smul]
    change g (((W₀ K).presheaf.map (C₀ K p).leTop.op (kW K c)) * e (r s))=
      c • g (e (r s))
    rw [map_mul,original_actual_W_named_cell_ring_read_scalar K p c,Algebra.smul_def]

theorem original_actual_W_named_HZero_cell_coordinate_apply (h : ℤ) (q : ℕ) (p : Cell.{u})
    (s : Γ(M K h q,⊤)) :
    originalActualWNamedHZeroCellCoordinate K h q p s =
      originalActualWNamedCellRingRead K p (originalActualWNamedGlobalCellCoefficient K h q p s) := rfl

theorem original_actual_W_named_HZero_cell_nonempty (p : Cell.{u}) : ((C₀ K p : (W₀ K).Opens) : Set (W₀ K)).Nonempty := by
  have hn : Nonempty (Spec (CommRingCat.of (B K)) : Scheme.{u}) := by
    change Nonempty (PrimeSpectrum (B K))
    infer_instance
  obtain ⟨x⟩ := hn
  refine ⟨b K p x,?_⟩
  have hR : (b K p).opensRange=C₀ K p := original_actual_Euler_seam_cell_range K p.1.down p.2.down
  exact (congrArg (fun U : (W₀ K).Opens => b K p x∈U) hR).mp
    (Scheme.Hom.mem_opensRange.mpr ⟨x,rfl⟩)

theorem original_actual_W_named_line_has_frames (h : ℤ) (q : ℕ) : HasNativeCofinalFrames (M K h q) := by
  intro U x hx
  have H : x∈⨆ p : Cell.{u}, C₀ K p := (lift_cover K (v K) (z K)).ge (Opens.mem_top x)
  obtain ⟨p,hp⟩ := Opens.mem_iSup.mp H
  exact ⟨U⊓C₀ K p,inf_le_left,⟨hx,hp⟩,⟨restrictNativeFrame (M K h q) (homOfLE inf_le_right)
    (originalCobleWNamedBidegreeCellFrame K (v K) (z K) h q p.1.down p.2.down)⟩⟩

theorem original_actual_W_named_HZero_cell_coordinate_injective (h : ℤ) (q : ℕ) (p : Cell.{u}) :
    Function.Injective (originalActualWNamedHZeroCellCoordinate K h q p) := by
  let _ : IsIntegral (W₀ K) := originalCobleDVRSecondGlobalW_isIntegral K (v K)
  let P (D : (W₀ K).Opens) : Prop := ∀ hD : D ≤ ⊤,
    Function.Injective ((M K h q).presheaf.map (homOfLE hD).op)
  have hP : P (⊤⊓C₀ K p) := fun _ =>
    restriction_injective_to_dense_open (M K h q) (original_actual_W_named_line_has_frames K h q)
      (C₀ K p) ⊤ (original_actual_W_named_HZero_cell_nonempty K p)
  have hi := (show P (C₀ K p) from (top_inf_eq (C₀ K p)) ▸ hP) le_top
  exact (originalActualWNamedCellRingRead K p).injective.comp
    (((F K h q).linearEquiv p (C₀ K p) le_rfl).symm.injective.comp hi)

end EPIPaperISexticProj.E0AlgebraicSpecialization
