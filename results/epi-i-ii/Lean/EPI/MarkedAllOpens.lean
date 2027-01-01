import EPI.BasePush
import EPI.MarkedPush
import TauCeti.AlgebraicGeometry.Blowup.AwayFromCenter
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.Polynomial.Basic

/-! Every base open, with its actual restriction maps. These are
isomorphisms of sheaves of rings and of modules on the affine plane. -/
namespace EPI.MarkedCenter
open AlgebraicGeometry CategoryTheory TopologicalSpace BiranII EPIOneMarkedRees
open EPI.ChartExtension EPI.PolynomialJet EPI.StructurePush
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K] (n : ι → ℕ) (p : ι → K × K)

abbrev π := reesProjToBaseSpec (center p)
abbrev base := baseIdeal (intersection n p)

theorem compact : CompactSpace (blowup (center p)) :=
  TauCeti.AlgebraicGeometry.compactSpace_proj_reesAlgebra (IsNoetherian.noetherian _)

theorem quasiSeparated : QuasiSeparatedSpace (blowup (center p)) := by
  unfold blowup
  infer_instance

theorem qc : QuasiCompact (π p) := by
  have := compact p
  exact quasiCompact_of_compactSpace _

variable [Fintype ι]

theorem structure_iso : IsIso (comparison (π p)) := by
  have := compact p
  have := quasiSeparated p
  exact comparison_of_coeff (π p) (coefficient (center p)) (coefficient_spec _) (center_bijective p)

theorem all_opens (U : (Spec (.of (R K))).Opens) :
    IsIso ((π p).app U) := by
  have := structure_iso p
  exact on_all (π p) U

variable (hp : Function.Injective p)

include hp in
theorem weighted_iff (U : (Spec (.of (R K))).Opens) (s : Γ(Spec (.of (R K)), U)) :
    s ∈ (base n p).sections U ↔
      ((π p).app U).hom s ∈ (sheaf n p).sections (π p ⁻¹ᵁ U) := by
  have := qc p
  exact lift_iff (π p) _ _ U s (pushforward n p hp)

include hp in
theorem all_opens_unique (U : (Spec (.of (R K))).Opens) (s : Γ(blowup (center p), π p ⁻¹ᵁ U)) :
    s ∈ (sheaf n p).sections (π p ⁻¹ᵁ U) ↔
      ∃! t : Γ(Spec (.of (R K)), U), t ∈ (base n p).sections U ∧ ((π p).app U).hom t = s := by
  have := qc p
  have := structure_iso p
  exact unique_lift_of_eq (π p) _ _ U s (pushforward n p hp)

def canonical : (base n p).sheaf ⟶ (Scheme.Modules.pushforward (π p)).obj (sheaf n p).sheaf := by
  letI := qc p
  exact StructurePush.lift (π p) (sheaf n p) (base n p) (pushforward n p hp)

theorem canonical_isIso : IsIso (canonical n p hp) := by
  have := qc p
  have := structure_iso p
  exact lift_isIso (π p) _ _ (pushforward n p hp)

/-- The component-wise square, expressed before specializing the schemes
to keep the type of the direct image explicit. -/
def Commutes {X Y : Scheme} (f : X ⟶ Y) (F : X.IdealSheafData) (G : Y.IdealSheafData)
    (φ : G.sheaf ⟶ (Scheme.Modules.pushforward f).obj F.sheaf) : Prop :=
  ∀ (U : Y.Opens) (s : Γ(G.sheaf, U)),
    Scheme.Modules.Hom.app F.sheafι (f ⁻¹ᵁ U) (Scheme.Modules.Hom.app φ U s) =
      (f.app U).hom (Scheme.Modules.Hom.app G.sheafι U s)

theorem lift_commutes {X Y : Scheme} (f : X ⟶ Y) [QuasiCompact f]
    (F : X.IdealSheafData) (G : Y.IdealSheafData) (he : F.map f = G) :
    Commutes f F G (StructurePush.lift f F G he) := lift_apply f F G he

theorem canonical_apply : Commutes (π p) (sheaf n p) (base n p) (canonical n p hp) := by
  have := qc p
  exact lift_commutes (π p) (sheaf n p) (base n p) (pushforward n p hp)

def pushIso : (base n p).sheaf ≅ (Scheme.Modules.pushforward (π p)).obj (sheaf n p).sheaf :=
  @asIso _ _ _ _ _ (canonical_isIso n p hp)

end
end EPI.MarkedCenter
