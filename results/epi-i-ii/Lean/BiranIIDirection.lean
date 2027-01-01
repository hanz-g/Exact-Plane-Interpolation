import BiranIIExp
import BiranIIBinaryForm

/-! Coordinate vector fields produce tangent directions and separated
    formal arcs through a fixed point of a smooth two-dimensional chart. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

structure Frame (K A : Type*) [Field K] [CommRing A] [Algebra K A] where
  X : Module.End K A
  Y : Module.End K A
  hx : derivationRule X
  hy : derivationRule Y
  comm : Commute X Y
  x : A
  y : A
  xx : X x = 1
  xy : X y = 0
  yx : Y x = 0
  yy : Y y = 1

variable (T : Frame K A) (q : K × K)

def direction : Module.End K A := q.1 • T.X + q.2 • T.Y

theorem direction_rule : derivationRule (direction T q) := by
  intro a b
  change q.1 • T.X (a*b) + q.2 • T.Y (a*b) =
    (q.1 • T.X a + q.2 • T.Y a) * b + a * (q.1 • T.X b + q.2 • T.Y b)
  simp only [T.hx a b,T.hy a b,Algebra.smul_def]
  ring

theorem direction_comm : Commute (q.1 • T.X) (q.2 • T.Y) := by
  unfold Commute SemiconjBy
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,T.comm.eq,smul_comm]

variable [CharZero K] (p : A →ₐ[K] K)

def chartMove (q : K × K) : A →ₐ[K] PowerSeries K :=
  expArc p (direction T q) (direction_rule T q)

theorem chart_move_injective : Function.Injective (chartMove T p) := by
  intro u v h
  have e (a : A) := congrArg (fun z : A →ₐ[K] PowerSeries K => PowerSeries.coeff 1 (z a)) h
  apply Prod.ext
  · simpa [chartMove,exp_coeff,direction,T.xx,T.yx] using e T.x
  · simpa [chartMove,exp_coeff,direction,T.xy,T.yy] using e T.y

def chartPartial (m n : ℕ) : Module.End K A :=
  ((m.factorial : K) * n.factorial)⁻¹ • (T.X ^ m * T.Y ^ n)

def chartTaylor (r : ℕ) : A →ₗ[K] Layer K r :=
  LinearMap.pi (fun i : Fin (r+1) => p.toLinearMap.comp (chartPartial T i.val i.rev.val))

end
end BiranII
