import BiranIISites
import Mathlib.Algebra.MvPolynomial.Eval

/-! The original actual binary-plane Hasse jet rows are polynomial in
the four entries of the true moving two-coordinate matrix on each
original labelled inner plane. This is an exact coefficient readback
for the original atSites (not a second evaluation model). It is the
polynomial block needed for the general PGL₂ matching rank-open. -/
namespace BiranII.NativeMatrixMovedJetRows
open BiranII LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v w
variable {k : Type u} [Field k] {ι : Type v} {J : Type w}

abbrev MotionVariable (ι : Type v) := ι × (Fin 2 × Fin 2)
abbrev MotionRing (k : Type u) [CommRing k] (ι : Type v) :=
  MvPolynomial (MotionVariable ι) k

def matrixMovedPoint (q : MotionVariable ι → k) (i : ι) (p : k × k) : k × k :=
  (q (i,0,0)*p.1+q (i,0,1)*p.2,q (i,1,0)*p.1+q (i,1,1)*p.2)

def motionCoord (i : ι) (p : k × k) (a : Fin 2) : MotionRing k ι :=
  MvPolynomial.X (i,a,0)*MvPolynomial.C p.1+
    MvPolynomial.X (i,a,1)*MvPolynomial.C p.2

def motionHasseEntry (i : ι) (p : k × k) (m n j : ℕ) (b : Fin (j+1)) :
    MotionRing k ι :=
  ((motionCoord i p 0)^(m-b.val) * (m.choose b.val : MotionRing k ι)) *
    ((motionCoord i p 1)^(n-b.rev.val) * (n.choose b.rev.val : MotionRing k ι))

theorem actual_motionHasseEntry_specialization
    (q : MotionVariable ι → k) (i : ι) (p : k × k) (m n j : ℕ) (b : Fin (j+1)) :
    MvPolynomial.eval q (motionHasseEntry i p m n j b) =
      deltaJet (matrixMovedPoint q i p) m n j b := by
  simp [motionHasseEntry,motionCoord,matrixMovedPoint,deltaJet,digit]

theorem actual_atSites_coefficient
    (n : J → ℕ) (p : J → k × k) (D : ℕ) (c : Lower k D)
    (a : J) (e : Fin (n a)) (b : Fin (e.val+1)) :
    atSites n p D c a e b =
      ∑ m : Fin D, ∑ l : Fin (m.val+1),
        c m l * deltaJet (p a) l.val l.rev.val e.val b := by
  classical
  change truncatedJet (p a) (n a) D c e b = _
  rw [truncatedJet,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  change (hasseLayer (p a) m.val e.val (c m)) b = _
  change (∑ l : Fin (m.val+1), c m l • deltaJet (p a) l.val l.rev.val e.val) b = _
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

def universalMotionJetRow (i : ι) (p : k × k) (D : ℕ) (c : Lower k D)
    (e : ℕ) (b : Fin (e+1)) : MotionRing k ι :=
  ∑ m : Fin D, ∑ l : Fin (m.val+1),
    MvPolynomial.C (c m l) * motionHasseEntry i p l.val l.rev.val e b

theorem actual_matrix_moved_atSites_polynomial_readback
    (q : MotionVariable ι → k) (i : ι)
    (n : J → ℕ) (p : J → k × k) (D : ℕ) (c : Lower k D)
    (a : J) (e : Fin (n a)) (b : Fin (e.val+1)) :
    MvPolynomial.eval q (universalMotionJetRow i (p a) D c e.val b) =
      atSites n (fun a' => matrixMovedPoint q i (p a')) D c a e b := by
  rw [actual_atSites_coefficient]
  simp only [universalMotionJetRow,map_sum,map_mul,MvPolynomial.eval_C,
    actual_motionHasseEntry_specialization]

end
end BiranII.NativeMatrixMovedJetRows
