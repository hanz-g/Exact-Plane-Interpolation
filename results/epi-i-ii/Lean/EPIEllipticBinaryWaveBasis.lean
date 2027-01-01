import EPIEllipticBinaryEquivalence

/-! The reduction to the base wave space is linear over the Laurent field. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {u v : ℤ → LaurentSeries K} {c : ℤ → ℤ → LaurentSeries K}
open Matrix
variable [CharZero K]


omit [CharZero K] in
def toCharacters (R : L₀ˣ) (p : 0 < t) (s : (t:ℤ) = h*n) (e : 2*N = n+h) :
    waves n h N R →ₗ[L₀] solutions n h N (parameter K) R where
  toFun A := ⟨pack t A.val,Base.automorphic A.property p s e⟩
  map_add' x y := by
    apply Subtype.ext
    funext v d
    change pack t (x.val+y.val) v d = pack t x.val v d + pack t y.val v d
    simp only [pack,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    apply Subtype.ext
    funext v d
    change pack t (a • x.val) v d = a * pack t x.val v d
    simp only [pack,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

def scalarEquiv (R : L₀ˣ) (q : 0 < n) (p : 0 < t) (s : (t:ℤ) = h*n) (e : 2*N = n+h) :
    waves n h N R ≃ₗ[L₀] solutions n h N (parameter K) R :=
  LinearEquiv.ofBijective (toCharacters R p s e) (by
    constructor
    · exact fun x y w => Subtype.ext (pack_injective n p (congrArg Subtype.val w))
    intro c
    obtain ⟨x,⟨a,b⟩,_⟩ := (fourier_iff q p s e (c:=c.val) (R:=R)).mp c.property
    exact ⟨⟨x,a⟩,Subtype.ext b⟩)

end
end EPI.Elliptic.Binary
