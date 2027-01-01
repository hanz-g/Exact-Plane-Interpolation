import EPI.SeamLocalDiskNormal

/-! The finite bridge equations have an invertible two by two Jacobian transverse to any good plane coordinate. -/
namespace EPI.Incidence.Coble.LocalDisk
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet EPI.Incidence.Coble.NodeLocal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {m : ℕ} {J : Bin A} {D : Fin (m+1) → Bin A}
variable {h u v : A}

variable {i : Fin 2} {t r : K} {s : A} {E : Fin (m+1) → Bin K}

def good (z : Fin 2 → K) (i : Fin 2) (g : Bin K) := eval z (pderiv i.rev g) ≠ 0

theorem good_exists (h : ¬ Singular z g) (e : eval z g = 0) : ∃ i, good z i g := by
  by_contra! b
  apply h
  refine ⟨e,fun j => ?_⟩
  have p := b j.rev
  simpa [good] using p

theorem free_partial (i : Fin 2) (z : Fin 2 → K) (f : Bin K) (t : K) :
    eval ![t,z i.rev] (pderiv 1 (freeze i (z i) f)) = eval z (pderiv i.rev f) := by
  change eval _ (pderiv 1 (PlaneBlowup.restrict _ _ _)) = _
  rw [restrict_partial,restrict_value,Matrix.cons_val_one]
  exact congrArg (fun u => eval u (pderiv i.rev f)) (graft_eta i z)

theorem finite_det (b : good z i f) (d : SimpleFinite (fiberAt z E))
    (p : atPair t 1 (fiberAt z E) = 0) :
    Independent ![t,z i.rev] (freeze i (z i) f) (cylinder i (z i) E) := by
  rw [Independent,detRows,rowAt,fixed_partial,map_zero,zero_mul,
    rowAt,free_partial,rowAt,cylinder_partial,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero b (d t p))

def bridgeEq (i : Fin 2) (a h : A) (J : Bin A) := freeze i a J - C h * X 0

theorem bridge_map (k : ρ h = 0) (u : ρ a = z i) (J : Bin A) :
    MvPolynomial.map ρ (bridgeEq i a h J) = freeze i (z i) (MvPolynomial.map ρ J) := by
  rw [bridgeEq,map_sub,freeze_map,map_mul,map_C,k,u,map_zero,zero_mul,sub_zero]
  rfl

theorem sliced (l : Thick ρ al) (k : ρ h = 0) (u : ρ a = z i)
    (b : good z i (MvPolynomial.map ρ J)) (d : SimpleFinite (fiberAt z (MvPolynomial.map ρ ∘ D)))
    (e : eval z (MvPolynomial.map ρ J) = 0)
    (p : atPair t 1 (fiberAt z (MvPolynomial.map ρ ∘ D)) = 0) :
    ∃! y, ρ ∘ y = ![t,z i.rev] ∧ eval y (bridgeEq i a h J) = 0 ∧
      eval y (cylinder i a D) = 0 := by
  refine inverse l ?_ ?_ ?_
  · rw [bridge_map k u,cylinder_map,u]
    exact finite_det b d p
  · rw [map_zero,bridge_map k u,freeze_value,Matrix.cons_val_one,Matrix.cons_val_zero,graft_eta,e]
  rw [map_zero,cylinder_map,u,at_pole,p]

end
end EPI.Incidence.Coble.LocalDisk
