import MainIActualJetAssembly
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.ZMod.Basic

/-! Between a certified modular minor and the original atSites of a fixed integral
configuration. No particular numerical determinant is assumed globally or discharged
by external code here. Any nonzero full-column minor suffices. -/
namespace PaperOneIntegerMinor
open BiranII Matrix
noncomputable section
abbrev Cols (D : ℕ) := Σ s : Fin D, Fin (s.val+1)
abbrev Rows {ι : Type*} (n : ι → ℕ) := Σ i : ι, Cols (n i)
variable {ι K : Type*} [Field K] {n : ι → ℕ} {D : ℕ}
def flatten (v : Lower K D) : Cols D → K := fun a => v a.1 a.2

def actualSite (K : Type*) [Field K] (z : ι → ℤ × ℤ) : ι → K × K :=
  fun i => ((z i).1,(z i).2)
def idigit (x : ℤ) (a k : ℕ) : ℤ := x^(a-k) * a.choose k
def integral (z : ι → ℤ × ℤ) (n : ι → ℕ) (D : ℕ) : Matrix (Rows n) (Cols D) ℤ :=
  fun r c => idigit (z r.1).1 c.2.val r.2.2.val *
    idigit (z r.1).2 c.2.rev.val r.2.2.rev.val

theorem cast_idigit (x : ℤ) (a k : ℕ) : ((idigit x a k : ℤ) : K) = digit (x:K) a k := by
  simp [idigit,digit]
/-- Exactly the equality of the Hasse-coordinate row with its reduction-independent
integer polynomial; no sign, factorial normalization or arbitrary change of basis. -/
theorem coordinateEquation (z : ι → ℤ × ℤ) (v : Lower K D) (r : Rows n) :
    (atSites n (actualSite K z) D v r.1 r.2.1) r.2.2 =
      ∑ c : Cols D, ((integral z n D r c : ℤ) : K) * flatten v c := by
  classical
  rw [site_sum,Fintype.sum_sigma]
  simp only [Finset.sum_apply, layerAt, layerJet, hasseLayer, LinearMap.pi_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, deltaJet, integral,
    flatten, actualSite, Int.cast_mul, cast_idigit]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Square minor given by a (possibly redundant) row selector and all columns. -/
def selected (z : ι → ℤ × ℤ) (q : Cols D → Rows n) : Matrix (Cols D) (Cols D) ℤ :=
  fun a b => integral z n D (q a) b

theorem ofIntegralDet [CharZero K] (z : ι → ℤ × ℤ) (q : Cols D → Rows n)
    (hn : (selected z q).det ≠ 0) :
    Function.Injective (atSites n (actualSite K z) D) := by
  classical
  let A : Matrix (Cols D) (Cols D) K := (selected z q).map (Int.castRingHom K)
  have nonzero : A.det ≠ 0 := by
    have hc : ((selected z q).det : K) ≠ 0 := by exact_mod_cast hn
    change ((selected z q).map (fun x : ℤ => (x : K))).det ≠ 0
    rw [← Int.cast_det]
    exact hc
  have inj := Matrix.mulVec_injective_of_det_ne_zero nonzero
  intro u v huv
  have hv : A.mulVec (flatten u) = A.mulVec (flatten v) := by
    funext a
    have e := congrFun (congrFun (congrFun huv (q a).1) (q a).2.1) (q a).2.2
    simpa only [coordinateEquation,Matrix.mulVec,dotProduct,A,Matrix.map_apply,
      Int.coe_castRingHom,selected] using e
  have e := inj hv
  funext s a
  exact congrFun e ⟨s,a⟩

theorem ofModDet [CharZero K] (z : ι → ℤ × ℤ) (q : Cols D → Rows n) (p : ℕ)
    (hp : ((selected z q).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    Function.Injective (atSites n (actualSite K z) D) := by
  apply ofIntegralDet z q
  intro h
  apply hp
  change ((selected z q).map (fun x : ℤ => (x : ZMod p))).det = 0
  rw [← Int.cast_det,h,Int.cast_zero]

/-- At zero expected Euler characteristic a single certified modular square witness
suffices for every degree, via the actual polynomial inclusions. -/
theorem allDegreesOfSquareMod [CharZero K] [Fintype ι]
    (z : ι → ℤ × ℤ) (q : Cols D → Rows n) (p : ℕ)
    (hs : tri D = jetLength n)
    (hp : ((selected z q).map (Int.castRingHom (ZMod p))).det ≠ 0) (d : ℕ) :
    genericExact K n (d+1) := by
  apply PaperOneEndpoints.allDegreesOfWitnesses
  refine ⟨D,⟨hs.le,?_⟩,⟨actualSite K z,ofModDet z q p hp⟩,?_⟩
  · rw [← hs,tri_step]
    omega
  · intro bad
    omega
end
end PaperOneIntegerMinor
