import EPI.SeamNewtonRoots

/-! Nonzero leading coefficient, exact factorization and recovery over a geometric point of the center. -/
namespace EPI.Incidence.Coble.NewtonFrame
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame
open Polynomial Bridge
variable {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {f : ι → A} {g : ι → K}
variable {p : Polynomial K} {a b c d : K} {e : FieldOfDefinition →+* K}
variable {m n : ℕ}

variable {h : Fin 11 → K} {F : Polynomial A}

open EPI.Incidence.Coble.FastContacts
variable {x y l r : K} {M : Frame K} {v : Fin (11+1) → K}

variable {k : K} [CharZero K]

theorem Axes.form (w : Axes M x y l r a b k) (q : ReadsFast e v M) :
    ∃ c : K, c ≠ 0 ∧ along v x y l r = C c * nodes (fun i => a*parameters (point e) i+b) univ := by
  let f : Fin 11 → K := fun i => a*parameters (point e) i+b
  have u : Function.Injective f := fun _ _ h => parameter_inj (point_solves e) (opens e)
    (mul_left_cancel₀ w.slope_ne (add_right_cancel h))
  have d : (along v x y l r).natDegree ≤ Fintype.card (Fin 11) := by
    rw [Fintype.card_fin]
    exact along_degree _ _ _ _ _
  obtain ⟨c,t⟩ := factor u d (fun i => (w.roots q _).mpr ⟨i,rfl⟩)
  refine ⟨c,fun h => ?_,t⟩
  rw [h,map_zero,zero_mul] at t
  have j : Function.Surjective f := by
    intro y
    obtain ⟨i,b⟩ := (w.roots q y).mp (by rw [t,eval_zero])
    exact ⟨i,b.symm⟩
  have o := Set.finite_range f
  rw [Set.range_eq_univ.mpr j] at o
  exact Set.infinite_univ o

theorem Axes.read (w : Axes M x y l r a b k) (q : ReadsFast e v M) :
    Recovers (parameters (point e)) (along v x y l r) a b := by
  obtain ⟨c,n,t⟩ := w.form q
  rw [t]
  exact recover (marked_two e) (marked_three e) w.slope_ne n b
end
end EPI.Incidence.Coble.NewtonFrame
