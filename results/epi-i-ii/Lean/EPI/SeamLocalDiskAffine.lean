import EPI.SeamLocalDiskSlow

/-! The ordinary affine chart retains the projective smoothness and transversality tests on the complement of the marks. -/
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
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

variable {S : Expansion K 11} {L₀ : Expansion K 1}
variable {g₁ f₁ : Bin (PowerSeries K)} {q₁ : Bin (Geometric K)}
variable {T : FastContacts.Family e v q}

variable {P : Fin 2 → Geometric K} {s : Bin (Geometric K)}
variable {N : SlowContacts.Atlas T s}

theorem polar_first (b : F.IsHomogeneous d) (e : eval (planePoint p) F = 0)
    (u : p.1 * eval (planePoint p) (pderiv 1 F) = 0)
    (v : eval (planePoint p) (pderiv 2 F) = 0) :
    eval (planePoint p) (pderiv 0 F) = 0 := by
  have h := Image.diff_euler b (planePoint p)
  unfold planePoint at e u v
  simpa [Image.diff,Fin.sum_univ_three,planePoint,e,u,v] using h

theorem ordinary_lift (b : F.IsHomogeneous d) (a : Singular (markCoordinate p) (affine F)) :
    Singular (planePoint p) F := by
  obtain ⟨k,c⟩ := a
  rw [affine_value] at k
  have u : eval (planePoint p) (pderiv 1 F) = 0 := (affine_partial p F 0).symm.trans (c 0)
  have v : eval (planePoint p) (pderiv 2 F) = 0 := (affine_partial p F 1).symm.trans (c 1)
  refine ⟨k,fun i => ?_⟩
  fin_cases i
  · exact polar_first b k (by rw [u,mul_zero]) v
  · exact u
  exact v

theorem ordinary_trans [CharZero K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (h : ¬ OnMark (point e) (planePoint p))
    (a : eval (markCoordinate p) (affine F) = 0) (b : eval (markCoordinate p) (X 0) = 0) :
    ¬ Tangent (markCoordinate p) (affine F) (X 0) := by
  rw [affine_value] at a
  rw [eval_X] at b
  have k : p.1 = 0 := b
  intro y
  have t := y 0 1
  simp only [pderiv_X_self,map_one,pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
    map_zero,zero_mul,one_mul] at t
  have v : eval (planePoint p) (pderiv 2 F) = 0 :=
    (affine_partial p F 1).symm.trans (by simpa using t)
  have u := polar_first l.degree a (by rw [k,zero_mul]) v
  apply crossing_line e l h a (by rw [eval_X];exact k)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [u,v]

end
end EPI.Incidence.Coble.LocalDisk
