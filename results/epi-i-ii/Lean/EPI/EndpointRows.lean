import EPI.EndpointBinary

/-! Top homogeneous rows of an arbitrary degree-filtered family of
actual polynomial subspaces, with strict cutoffs starting at zero. -/
namespace EPI.Endpoint
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false

open EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {f g : R K} {i : Fin 2} {s u : ℕ}

variable (F : ℕ → Submodule K (R K)) [∀ n, Module.Finite K (F n)]

def layer (s : ℕ) := (F (s+1)).map (top s)

instance layer_finite (s : ℕ) : Module.Finite K (layer F s) := by
  unfold layer
  infer_instance

structure Filtered : Prop where
  zero : F 0 = ⊥
  small : ∀ s f, f ∈ F (s+1) → f.totalDegree ≤ s
  cut : ∀ s f, f ∈ F s ↔ f ∈ F (s+1) ∧ top s f = 0
  stable : ∀ s f, f ∈ F (s+1) → ∀ i : Fin 2, X i * f ∈ F (s+2)

namespace Filtered
variable {F} (h : Filtered F)
include h

theorem graded (s : ℕ) :
    finrank K (layer F s) + finrank K (F s) = finrank K (F (s+1)) := by
  let E := (top s).domRestrict (F (s+1))
  have a : (ker E).map (F (s+1)).subtype = F s := by
    ext f
    rw [h.cut]
    constructor
    · rintro ⟨x,e,rfl⟩
      exact ⟨x.property,mem_ker.mp e⟩
    · rintro ⟨y,z⟩
      exact ⟨⟨f,y⟩,mem_ker.mpr z,rfl⟩
  have b := E.finrank_range_add_finrank_ker
  rw [(Submodule.equivMapOfInjective _ (F (s+1)).subtype_injective (ker E)).finrank_eq,a] at b
  unfold E at b
  rw [range_domRestrict] at b
  exact b

omit [∀ n, Module.Finite K (F n)] in
theorem move (s : ℕ) (i : Fin 2) :
    multiple (X i) (layer F s) ≤ layer F (s+1) := by
  intro f t
  obtain ⟨_,⟨g,hg,rfl⟩,rfl⟩ := (mem_multiple ..).mp t
  refine ⟨X i * g,h.stable s g hg i,?_⟩
  rw [Nat.add_comm s,top_mul (show (X i : R K).totalDegree ≤ 1 by simp) (h.small _ _ hg),
    show top 1 (X i : R K) = X i from homogeneousComponent_eq_self (isHomogeneous_X _ _)]

theorem profile : Profile (fun n => finrank K (F n)) := by
  constructor
  · rw [h.zero,finrank_bot]
  intro s v
  change finrank K (F s) < finrank K (F (s+1)) at v
  have a := h.graded s
  have b : finrank K (layer F (s+1)) + finrank K (F (s+1)) =
      finrank K (F (s+2)) := h.graded (s+1)
  have c : 0 < finrank K (layer F s) :=
    (Nat.lt_add_left_iff_pos.mp (a.symm ▸ v : finrank K (F s) <
      finrank K (layer F s) + finrank K (F s)))
  have t := strict_binary (h.move s 0) (h.move s 1) c
  have e (a b c d e : ℕ) (l : d+a=b) (r : e+b=c) (i : d+1 ≤ e) : 2*b+1 ≤ a+c := by omega
  exact e _ _ _ _ _ a b t

end Filtered

end
end EPI.Endpoint
