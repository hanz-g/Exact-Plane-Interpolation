import EPI.IncidenceField

/-! One number-field solution works over every algebraically closed field of characteristic zero. Transport all nonresonance tests along either realization. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

open EPI.Period EPI.Tail EPI.Moment.Rotation

variable {L : Type*} [Field L]

def point (e : FieldOfDefinition →+* L) : Point L := e ∘ modelPoint

theorem point_solves (e : FieldOfDefinition →+* L) : value system (point e) = 0 :=
  solution_map model_solves e

theorem point_unit (e : FieldOfDefinition →+* L) : IsUnit (jac (point e)).det :=
  det_unit_map model_unit e

theorem period_map (e : FieldOfDefinition →+* L) :
    periodOf (point e) = e (periodOf modelPoint) := by
  rw [periodOf,periodOf,map_div₀,map_ofNat]
  rfl

theorem period_order (e : FieldOfDefinition →+* L) (n : ℕ) (u : 0 < n) :
    periodOf (point e)^n ≠ 1 := by
  rw [period_map,← map_pow,← map_one e]
  intro a
  have b := congrArg loc (e.injective a)
  rw [map_pow,loc_period,map_one,← map_pow,← map_one incl] at b
  exact infinite_order n u (incl.injective b)

theorem clean_iff (e : FieldOfDefinition →+* L) (d m b : ℤ) :
    Clean (periodOf (point e)) d m b ↔ Clean w d m b := by
  rw [period_map]
  constructor
  · intro h n a y
    apply h n a
    apply Exceptional.map _ e
    apply Exceptional.pull loc
    rw [loc_period]
    exact Exceptional.map y incl
  intro h n a y
  apply h n a
  apply Exceptional.pull incl
  rw [← loc_period]
  exact Exceptional.map (Exceptional.pull e y) loc

theorem all_embeddings {d m : ℕ} (s : Strip d m) (l : 8184 ≤ m) :
    ∃ r : Model d m, r.Ranks ∧
      ∀ e : FieldOfDefinition →+* L, Clean (periodOf (point e)) d m r.b := by
  obtain ⟨r,u,v⟩ := selected s l
  exact ⟨r,u,fun e => (clean_iff e ..).mpr v⟩

theorem global_exact (e : FieldOfDefinition →+* L) {d m : ℕ} (s : Strip d m)
    (t : 8184 ≤ m → Transfer (periodOf (point e)) d m)
    (K : Type*) [Field K] [CharZero K] :
    BiranII.genericExact K (fun _ : Fin 10 => m) (d+1) :=
  strip_exact s (fun l r v h => t l r v ((clean_iff e ..).mpr h)) K

def embed (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    FieldOfDefinition →+* K :=
  (IsAlgClosed.lift (R:=ℚ) (S:=FieldOfDefinition) (M:=K)).toRingHom

def marked (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : Point K :=
  point (embed K)

theorem complex_criterion {d m : ℕ} (s : Strip d m) (l : 8184 ≤ m) :
    ∃ r : Model d m, r.Ranks ∧ Clean (periodOf (marked ℂ)) d m r.b := by
  obtain ⟨r,u,v⟩ := all_embeddings (L:=ℂ) s l
  exact ⟨r,u,v (embed ℂ)⟩

end Marked

end
end EPI.Incidence
