import EPIEllipticBinaryAllRows

/-! Unique binary coordinates for every symmetric fibre sequence. The first n+1 Fourier coefficients suffice. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {u v : ℤ → LaurentSeries K} {c : ℤ → ℤ → LaurentSeries K}
open Matrix
variable [CharZero K]


theorem independent (p : 0 < t) {x y : Fin (n+1) → L₀} (e : combine t x = combine t y) :
    x = y := by
  let M := fibreMatrix (0:P₀) t n
  have b (z : Fin (n+1) → L₀) (j : Fin (n+1)) :
      HasSum (fun d : ℕ => combine t z d * jet (includePS K 0) d j.val) (M.mulVec z j) := by
    have h := row_sum (0:P₀) p (fun i _ => z i) 0 j.val
    simp only [M,fibreMatrix,mulVec,dotProduct,Matrix.of_apply]
    simpa only [combine,pack,mul_comm] using h
  have r : M.mulVec x = M.mulVec y := by
    funext j
    have a := b x j
    rw [e] at a
    exact a.unique (b y j)
  have a := congrArg (M⁻¹.mulVec) r
  rw [mulVec_mulVec,mulVec_mulVec,nonsing_inv_mul _ (fibre_unit p _ _),
    one_mulVec,one_mulVec] at a
  exact a

def window (K : Type*) [Field K] (t n : ℕ) :
    (Fin (n+1) → LaurentSeries K) →ₗ[LaurentSeries K] (Fin (n+1) → LaurentSeries K) where
  toFun w j := combine t w j.val
  map_add' x y := by funext j; simp only [combine,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    funext j
    simp only [combine,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc]

theorem coordinates (q : 0 < n) (p : 0 < t) (a : Mirror t n u) :
    ∃! x : Fin (n+1) → L₀, combine t x = u := by
  have j : Function.Injective (window K t n) := fun x y e =>
    independent p ((combination p x).unique (combination p y) q (congrFun e))
  obtain ⟨x,l⟩ := LinearMap.surjective_of_injective j (fun i => u i.val)
  have b := (combination p x).unique a q (congrFun l)
  exact ⟨x,b,fun y e => independent p (e.trans b.symm)⟩

end
end EPI.Elliptic.Binary
