import EPIEllipticTateLineSimpleDeterminant

/-! Transfer a scalar theta null vector to a mirrored binary vector at the marked point. The resulting vector has a convergent Laurent expansion in every row. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

open PowerSeries

open Homogeneous
variable {n N : ℕ} {l r L R δ : PowerSeries K}
  {v : Fin (n+1) → Kˣ → K} {T : Fin (n+1) → PowerSeries K}
  {J : Disc (sq_lt hq) p}

local notation "P₁" => PowerSeries (PowerSeries K)
variable {s : ℕ → ℤ} {x y : PowerSeries (PowerSeries K)}

variable [CharZero K] {m : ℤ}

def origin (q p : Kˣ) (x y : P₁) : Prop :=
  left q 1 p * constantCoeff (constantCoeff x) + right q 1 p * constantCoeff (constantCoeff y) = 0

theorem transfer (hq : ‖(q : K)‖ < 1) (hp : cl q p ≠ 1) (hm : m ≠ 0) (d : n < 2*N)
    {W : Fin (n+1) → ℤ → K}
    (w : ∀ i, Expansion hq (a⁻¹*p^i.val) N (v i) (W i))
    (b : Stair n s) (f : Scalar.test X 1 (fun i => (s (n-i)).toNat)
      (fun i => taylor m p (W i))) (o : origin q p x y) :
    ∃ (A : Fin (n+1) → ℤ → K),
      (∀ i, A i ∈ Space (q^2) (residualWeight q p a N n i.val) (2*N-n)) ∧
      Mirrored q (p^n/a) ((n:ℤ)-N) A ∧
      FlatJet n s (fun i => coeff i (form C (fun j => taylor m p (A j)) x y)) ∧
      (A = 0 → W = 0) := by
  let J := canonical (sq_lt hq) p m
  obtain ⟨l,r,L,R,c⟩ := J.columns (hq:=hq)
  have hw : Inputs hq p a N v := fun i => (canonical hq p m).toRep ((w i).germ p m)
  have e : constantCoeff (constantCoeff (C l*x+C r*y)) = 0 := by
    rw [map_add,map_mul,map_mul,constantCoeff_C,constantCoeff_C,map_add,map_mul,map_mul,
      J.value c.first,J.value c.second]
    exact o
  obtain ⟨G,V,A,hg,ha,rev,j,k⟩ := c.lifted hp (by norm_num) d hw (c.simple hp hm)
    (fun i => input_germ (w i) m) b f e
  refine ⟨A,?_,rev,?_,?_⟩
  · intro i
    obtain ⟨_,z,hz,_⟩ := ha i
    rw [← hz]
    exact z.property
  · rw [show (fun i => taylor m p (A i)) = V by
      exact funext fun i => ((ha i).read (hg i)).symm]
    exact j
  · intro z
    exact funext fun i => (w i).detect (congrFun (k z) i)

end
end EPI.Elliptic.TateLine
