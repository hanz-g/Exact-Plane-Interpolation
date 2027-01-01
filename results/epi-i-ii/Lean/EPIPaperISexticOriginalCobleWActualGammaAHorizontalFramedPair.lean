import EPIPaperISexticOriginalCobleWActualGammaAHorizontalPointRows
import EPIPaperISexticOriginalCobleWActualHorizontalEdgeOverGammaA
import EPIPaperISexticOriginalCobleWChosenNativeRowFramedPoint
import EPIPaperISexticOriginalCobleWActualEulerPhysicalFrameCover

/-! The actual original horizontal Z-to-X edge is covered by pairs
of native Γ_A finite and reciprocal framed refinements, with both
actual denominator ancestors kept explicitly. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q₀ : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q₀
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev p₀ (a : Ax.{u}) : Cell.{u} := (ULift.up 1,a)
private abbrev p₁ (a : Ax.{u}) : Cell.{u} := (ULift.up 0,a)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev AChart := originalCobleGammaConormalAChart K
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)
private abbrev R (A : D K) (r : actualReesIndex ((originalCobleDVRSecondCenter K (v K)).ideal (U K A))) :
    OriginalCobleWNativeChosenRow K (v K) := ⟨U K A,r⟩
private abbrev J (A : D K) (r : actualReesIndex ((originalCobleDVRSecondCenter K (v K)).ideal (U K A))) (d : ℕ) :=
  OriginalCobleWNativeChosenRowFramedRefinement K (v K) (R K A r) d
private abbrev F (A : D K) (r : actualReesIndex ((originalCobleDVRSecondCenter K (v K)).ideal (U K A)))
    (p_z : W K (v K) ⟶ Proj (grade K)) (d : ℕ) (p : Cell.{u}) (S : J K A r d) :=
  originalCobleWNativeChosenRowFramedCellData K (v K) p_z d p (R K A r) S

structure OriginalCobleWActualGammaAHorizontalFramedPair
    (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀)
    (p_z : W K (v K) ⟶ Proj (grade K)) (d : ℕ) (a : Ax.{u}) (x : W K (v K)) where
  row₀ : OriginalCobleWActualGammaARow K A Q₀ a.down
  row₁ : OriginalCobleWActualGammaAReciprocalRow K A Q₀ P₀ a.down
  frame₀ : J K A row₀.index d
  frame₁ : J K A row₁.index d
  mem₀ : x∈(F K A row₀.index p_z d (p₀ a) frame₀).physical
  mem₁ : x∈(F K A row₁.index p_z d (p₁ a) frame₁).physical

def originalCobleWActualGammaAHorizontalFramedPairLeft
    {A : D K} {Q₀ : Q K A} {P₀ : P K A Q₀} {p_z : W K (v K) ⟶ Proj (grade K)}
    {d : ℕ} {a : Ax.{u}} {x : W K (v K)}
    (S : OriginalCobleWActualGammaAHorizontalFramedPair K A Q₀ P₀ p_z d a x) :
    OriginalCobleWActualEulerFramedIndex K A Q₀ P₀ d (p₀ a) :=
  ⟨.gammaA rfl S.row₀,S.frame₀⟩

def originalCobleWActualGammaAHorizontalFramedPairRight
    {A : D K} {Q₀ : Q K A} {P₀ : P K A Q₀} {p_z : W K (v K) ⟶ Proj (grade K)}
    {d : ℕ} {a : Ax.{u}} {x : W K (v K)}
    (S : OriginalCobleWActualGammaAHorizontalFramedPair K A Q₀ P₀ p_z d a x) :
    OriginalCobleWActualEulerFramedIndex K A Q₀ P₀ d (p₁ a) :=
  ⟨.gammaAReciprocal rfl S.row₁,S.frame₁⟩

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_horizontal_edge_point_has_GammaA_framed_pair
    (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (p_z : W K (v K) ⟶ Proj (grade K)) (d : ℕ)
    (hA : pullback.snd (AChart K) (q K)≫p_z=originalCobleDVRActualGammaAFiniteEulerProjection K A Q₀)
    (a : Ax.{u}) (x : W K (v K)) (hx : x∈C K (v K) p_z (p₀ a)⊓C K (v K) p_z (p₁ a)) :
    Nonempty (OriginalCobleWActualGammaAHorizontalFramedPair K A Q₀ P₀ p_z d a x) := by
  have hBase := original_Coble_W_actual_different_horizontal_edge_over_GammaA K (v K) p_z a x hx
  have hZ : p_z x∈Xo K a.down := (Scheme.Hom.mem_preimage p_z).mp hx.1.2
  obtain ⟨R₀,R₁,hR₀,hR₁⟩ := original_Coble_W_actual_GammaA_horizontal_point_both_native_rows K A Q₀ P₀
    p_z hA a.down x hZ hBase
  obtain ⟨E₀,hE₀⟩ := original_Coble_W_chosen_native_row_framed_refinement_at_point K (v K) p_z d
    (p₀ a) (R K A R₀.index) x hx.1 hR₀
  obtain ⟨E₁,hE₁⟩ := original_Coble_W_chosen_native_row_framed_refinement_at_point K (v K) p_z d
    (p₁ a) (R K A R₁.index) x hx.2 hR₁
  exact ⟨⟨R₀,R₁,E₀,E₁,hE₀,hE₁⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
