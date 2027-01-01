import EPI.TransverseEuler

/-! A rank-one projective motion may be subtracted from any marked velocity without changing the obstruction to lifting a plane equation. -/
namespace EPI.Incidence.Coble.Transverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {X₀ z : Input → K} {dx : Motion K} {w₀ : Ten → D K × D K}
variable {s' : Data (D K)} {Y : Output → K}
variable {i j₀ k l₀ : Ten} {p₁ : K × K} {ℓ : R K}

def field (v : Ten → K × K) (ℓ : R K) (q : K × K) : Motion K :=
  fun i r => eval (markCoordinate (v i)) ℓ * (markCoordinate q r - markCoordinate (v i) r)

theorem rank_one (u : f ∈ markedIdeal (v i)^m) (ℓ : R K) (q : K × K) (d : ℕ) :
    ℓ * radial q f d - direction (field v ℓ q i) f ∈ markedIdeal (v i)^m := by
  rw [radial,direction,mul_add,mul_sum,add_sub_assoc,← sum_sub_distrib]
  apply Ideal.add_mem
  · rw [nsmul_eq_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ u)
  apply Ideal.sum_mem
  intro j _
  rw [← mul_assoc,← sub_mul]
  apply preserves _ _ u
  rw [← pow_one (markedIdeal (v i)),mem_one,map_sub,map_mul,map_sub,eval_X,
    eval_C,eval_C,field,sub_self]

theorem invisible (b : f ∈ sections v a) (d : 0 < a.1.toNat) (c : ℓ.totalDegree ≤ 1)
    (q : K × K) : differential v a f (field v ℓ q) = 0 := by
  rw [differential_zero,lift_iff_fill]
  obtain ⟨h,k⟩ := mem_sections.mp b
  refine ⟨ℓ * radial q f a.1.toNat,?_,fun i => rank_one (k i) _ _ _⟩
  rw [mem_restrictTotalDegree]
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add c (radial_degree q h)).trans (by omega))

def general (v : Ten → K × K) := ∀ ⦃i k l⦄, i ≠ k → i ≠ l → k ≠ l → area v i k l ≠ 0

theorem projective_frame {v' : Ten → L × L} (p : MarkedPair π (site (point e)) v') : general v' := by
  intro i k l b c a
  exact ((((p k).1.sub (p i).1).mul ((p l).2.sub (p i).2)).sub
    (((p k).2.sub (p i).2).mul ((p l).1.sub (p i).1))).ne (area_ne e b c a)

end
end EPI.Incidence.Coble.Transverse
