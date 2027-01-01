import EPIEllipticBinaryCompanionBasis

/-! The unrestricted companion needs one extra polynomial. Only the first two constant terms must be nonzero. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
open LinearMap Module
open scoped TensorProduct
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {D : Coble.Div} (s : Torus K D)

variable (p : 0 < n) (q : 0 < (n:ℤ)-2*(numbers D).x)

variable (c : RegularPeriod s n)

variable {a u v : PowerSeries S} {x y : Rows S n} {d : ℕ}

variable {B V : Type*} [Field B] [Algebra B S] [AddCommGroup V] [Module B V]

variable {δ δ' : PowerSeries S}

variable [CharZero K]

def FrameTest (s : Torus K D) (S : Type*) [Field S] [Algebra L₀ S] [Algebra B S]
    (p : 0 < n) (q : 0 < (n:ℤ)-2*(numbers D).x) (c : RegularPeriod s n)
    (d : ℕ) (F : V →ₗ[B] Rows B n) {ι : Type*} (E : Module.Basis ι B V) : Prop :=
  ∃ A G J : Polynomial S, A.natDegree < d ∧ G.natDegree < d ∧ J.natDegree < d ∧ A.coeff 0 ≠ 0 ∧ G.coeff 0 ≠ 0 ∧
    let U := markedWave s.pointRoot (step n ((n:ℤ)-2*(numbers D).x))
    ∀ i, Suffix s p q c d (aligned (A : PowerSeries S) (extendAt S G (U 0)) (extendAt S G (U 1))
      (reframe J n (overRows S (F (E i)))))

theorem frame_iff (F : V →ₗ[B] Rows B n) {ι : Type*} (E : Module.Basis ι B V)
    (b : 0 < d) (l : ((n:ℤ)+1)/2-(numbers D).x ≤ d) :
    (∃ a g δ : PowerSeries S, constantCoeff a ≠ 0 ∧ constantCoeff g ≠ 0 ∧
      let U := markedWave s.pointRoot (step n ((n:ℤ)-2*(numbers D).x))
      ∀ x, Suffix s p q c d (aligned a (extendAt S g (U 0)) (extendAt S g (U 1))
        (reframe δ n (overRows S (F x))))) ↔ FrameTest s S p q c d F E := by
  let U := markedWave s.pointRoot (step n ((n:ℤ)-2*(numbers D).x))
  constructor
  · rintro ⟨a,g,δ,ha,hg,H⟩
    obtain ⟨aa,ab,ac⟩ := reduce_unit b ha
    obtain ⟨ga,gb,gc⟩ := reduce_unit b hg
    obtain ⟨ja,jc⟩ := reduce_shift δ b
    refine ⟨trunc d a,trunc d g,trunc d δ,aa,ga,ja,ab,gb,fun i => ?_⟩
    obtain ⟨y,w,t⟩ := (suffix_iff s p q c l).mpr (H (E i))
    exact (suffix_iff s p q c l).mp ⟨y,w,(companion_congr (U 0) (U 1) ac gc jc).mp t⟩
  rintro ⟨A,G,J,_,_,_,ha,hg,H⟩
  exact ⟨A,G,J,by rwa [Polynomial.constantCoeff_coe],by rwa [Polynomial.constantCoeff_coe],
    (companion_basis s p q c F l E).mpr H⟩

end
end EPI.Elliptic.Binary
