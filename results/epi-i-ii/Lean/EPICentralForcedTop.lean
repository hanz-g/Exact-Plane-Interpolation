import EPICentralScalarConditions

/-! The residual section implies all last exceptional rows, even for a signed residual. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open MvPolynomial
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam
open EPIPaperI.ActualInitialWeightIdeals
universe u v w
variable {K : Type u} [Field K] {B : Type w} [CommRing B]

open PlaneBlowup


attribute [local instance 2100] Field.toCommRing
open MarkedCharts MarkedSlice

namespace CentralJets
variable {v : Ten → K × K} {A : Div} {f : Bin K} {m : ℕ}
  (U : Actual v A f) (D : Div) (l : Ten) (z : TestRow A → K)

variable {B' T : Div} {s : Bin K} {a c : ℕ}

theorem depth_le (D : Div) (l : Ten) (e : D - (a • A + c • B') = T) :
    depth A D l a ≤ ordersOf B' l * c + ordersOf T l := by
  subst T
  simp only [depth,ordersOf,Prod.snd_sub,Prod.snd_add,Prod.smul_snd,Pi.sub_apply,
    Pi.add_apply,Pi.smul_apply]
  simp only [nsmul_eq_mul]
  apply Nat.sub_le_iff_le_add.mpr
  apply Int.toNat_le.mpr
  push_cast
  have u := mul_le_mul_of_nonneg_right (Int.self_le_toNat (A.2 l)) (Int.natCast_nonneg a)
  have w := mul_le_mul_of_nonneg_right (Int.self_le_toNat (B'.2 l)) (Int.natCast_nonneg c)
  rw [mul_comm (A.2 l)] at u
  rw [mul_comm (B'.2 l)] at w
  omega

theorem traced_order (g : Bin K) {n : ℕ} (e : g ∈ markedIdeal (v l) ^ n) :
    res _ (X 0) ^ n ∣ trace U l 0 _ rfl (res f g) := by
  change res _ (X 0) ^ n ∣ res (chartEq v A f l 0) (blow (v l) 0 g)
  rw [strict_factor 0 e,map_mul,map_pow]
  exact dvd_mul_right _ _

theorem tail_suffices (Y : Actual v B' s) (e : D - (a • A + c • B') = T)
    (r : sections v T) (u : Fin (a+1) → Coord f)
    (t : u (Fin.last a) = multiplier f s c (restrictTo v f T r)) :
    res _ (X 0) ^ depth A D l a ∣ trace U l 0 _ rfl (u (Fin.last a)) := by
  rw [t]
  change _ ∣ trace U l 0 _ rfl (res f s ^ c * res f r.val)
  rw [map_mul,map_pow]
  refine dvd_trans (pow_dvd_pow _ (depth_le D l e)) ?_
  rw [pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (traced_order U l s (Y.order l).1) c)
    (traced_order U l r.val (((mem_system _ _ _ _).mp r.property).2 l))

abbrev ShortRows (K : Type u) (A D : Div) (m : ℕ) :=
  (l : Ten) → (j : Fin m) → Fin (depth A D l j) → Fin (ordersOf A l) → K

theorem short_size (K : Type u) [Field K] (A D : Div) (m : ℕ) :
    Module.finrank K (ShortRows K A D m) =
      ∑ l : Ten, ∑ j : Fin m, depth A D l j * ordersOf A l := by
  simp [ShortRows,Module.finrank_pi_fintype]

variable [Infinite K]

def shortRows (h : ∀ l, Avoids v A f l) (m : ℕ) :
    (Fin (m+1) → Coord f) →ₗ[K] ShortRows K A D m :=
  LinearMap.pi fun l => LinearMap.pi fun j =>
    (LinearMap.proj j.castSucc).comp (localRows U D l z (h l) m)

theorem short_iff (Y : Actual v B' s) (e : D - (a • A + c • B') = T)
    (r : sections v T) (u : Fin (a+1) → Coord f)
    (t : u (Fin.last a) = multiplier f s c (restrictTo v f T r))
    (h : ∀ l, Avoids v A f l) :
    shortRows U D z h a u = 0 ↔ u ∈ charts U D z a := by
  rw [charts_kernel U D z h,LinearMap.mem_ker]
  constructor
  · intro b
    funext l j
    refine Fin.lastCases ?_ (fun i => congrFun (congrFun b l) i) j
    change localRows U D l z (h l) a u (Fin.last a) = 0
    rw [row_zero,shift_last,one_pow,mul_one]
    exact tail_suffices U D l Y e r u t
  · intro b
    funext l j
    exact congrFun (congrFun b l) j.castSucc

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
