import EPI.BridgeMembers

/-! Concrete cokernel of the fast restriction map. The old moving line gives exactly one nonzero direction in the eleven differences. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}
variable {x : Point K} {e : FieldOfDefinition →+* K} {a b : K}

variable {l : EPI.Incidence.value Marked.system x = 0} {o : Marked.Open x}

open Module

variable {i : Label}

def line (x : Point K) (a b : K) : forms K 2 22 := ⟨old x a b,old_hom _ _ _⟩
def delta (x : Point K) := differences x (line x 0 1)
def motionSpace (x : Point K) := Submodule.span K {delta x}
abbrev Fast (x : Point K) := (Fin 11 → K) ⧸ motionSpace x

def obstruction (x : Point K) : forms K 2 22 →ₗ[K] Fast x :=
  (motionSpace x).mkQ.comp (differences x)

theorem line_ne (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0) :
    delta x ≠ 0 := by
  rw [delta,Ne,difference_zero]
  exact fun h => one_ne_zero ((old_paired o l _ _).mp h)

theorem fast_rank (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0) :
    finrank K (Fast x) = 10 := by
  have h := Submodule.finrank_quotient_add_finrank (motionSpace x)
  have d : finrank K (motionSpace x) = 1 := finrank_span_singleton (line_ne o l)
  rw [d,finrank_pi,Fintype.card_fin] at h
  unfold Fast
  omega

theorem onto (o : Marked.Open x) : Function.Surjective (obstruction x) :=
  (motionSpace x).mkQ_surjective.comp (diff_surjective o)

theorem rematch (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0)
    (P : forms K 2 22) : obstruction x P = 0 ↔
      ∃ b, ∃ Q : Bin K, Q.IsHomogeneous 11 ∧
        P.val = C b * old x 0 1 + trace (axis K) (conic K) Q := by
  rw [obstruction,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
    motionSpace,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨b,r⟩
    let T := P - b • line x 0 1
    have t : paired x T.val := (difference_zero x T).mp (by
      rw [show T = _ from rfl,map_sub,map_smul,← r];exact sub_self _)
    obtain ⟨Q,h,d⟩ := interpolate l o T.property t
    change P.val - b • old x 0 1 = _ at d
    rw [smul_eq_C_mul,sub_eq_iff_eq_add,add_comm] at d
    exact ⟨_,_,h,d⟩
  rintro ⟨b,Q,h,d⟩
  have z := paired_trace l o h
  let T := P - b • line x 0 1
  have t : T.val = trace (axis K) (conic K) Q := by
    change P.val - b • old x 0 1 = _
    rw [smul_eq_C_mul,d,add_sub_cancel_left]
  rw [← t,← difference_zero] at z
  unfold T at z
  rw [map_sub,map_smul,sub_eq_zero] at z
  exact ⟨_,z.symm⟩

end
end EPI.Incidence.Coble.Bridge
