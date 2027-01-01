import EPI.ActualExtension
import EPI.MarkedCenter
import EPI.SheafSection

/-! Exact weighted ideal on a single genuine affine Rees scheme with all
ordered marks. It is the extension of the ideal sheaf cut out by the
intersection of the point powers. -/
namespace EPI.MarkedCenter
open BiranII EPIOneMarkedRees EPI.ChartExtension EPI.PolynomialJet
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K] (n : ι → ℕ) (p : ι → K × K)

abbrev sheaf := weighted (center p) (intersection n p)

variable [Fintype ι]

theorem coefficient_iff (hp : Function.Injective p) (f : R K) :
    coefficient (center p) f ∈ (sheaf n p).sections ⊤ ↔ f ∈ intersection n p := by
  constructor
  · intro h
    have hh := (coefficient_test (center p) (intersection n p) f).mp h
    apply Ideal.mem_iInf.mpr
    intro i
    obtain ⟨t,ht⟩ := test_chart p hp i
    have hI : intersection n p ≤ markedIdeal (p i) ^ n i := iInf_le _ i
    exact (ht (n i) f).mp (Ideal.map_mono hI (hh t))
  · exact coefficient_mem _ _ _

theorem sections_eq (hp : Function.Injective p) :
    (sheaf n p).sections ⊤ = (intersection n p).map (coefficient (center p)) := by
  have e : ((sheaf n p).sections ⊤).comap (coefficient (center p)) = intersection n p :=
    Ideal.ext (coefficient_iff n p hp)
  exact (Ideal.map_comap_of_surjective _ (center_bijective p).2 _).symm.trans
    (congrArg (Ideal.map (coefficient (center p))) e)

theorem unique_global (hp : Function.Injective p) (s : Γ(blowup (center p), ⊤)) :
    s ∈ (sheaf n p).sections ⊤ ↔
      ∃! f : R K, f ∈ intersection n p ∧ coefficient (center p) f = s := by
  have h : Function.Bijective (coefficient (center p)) := center_bijective p
  obtain ⟨f,rfl⟩ := h.2 s
  rw [coefficient_iff n p hp]
  exact ⟨fun hf => ⟨f,⟨hf,rfl⟩,fun _ hg => h.1 hg.2⟩,
    fun ⟨g,hg,_⟩ => (h.1 hg.2) ▸ hg.1⟩

theorem same_jet (hp : Function.Injective p) {d : ℕ} (c : Lower K d) :
    coefficient (center p) (polynomial K d c) ∈ (sheaf n p).sections ⊤ ↔
      atSites n p d c = 0 :=
  (coefficient_iff n p hp _).trans (polynomial_iff_intersection n p c)

def sheafEquiv (hp : Function.Injective p) :
    letI := SheafSection.scalars (sheaf n p) (coefficient (center p)) K
    (intersection n p).restrictScalars K ≃ₗ[K] Γ((sheaf n p).sheaf, ⊤) :=
  SheafSection.equivalence _ _ _ K (coefficient_iff n p hp) (center_bijective p)

theorem sheafEquiv_apply (hp : Function.Injective p)
    (f : (intersection n p).restrictScalars K) :
    Scheme.Modules.Hom.app (sheaf n p).sheafι ⊤ (sheafEquiv n p hp f) =
      coefficient (center p) f.val := rfl

end
end EPI.MarkedCenter
