import EPI.SmoothChange

/-! Straight polynomial paths with exact first derivative and preservation of all coefficient degree cutoffs. -/
namespace EPI.Incidence.Coble.Smoothing
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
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
variable {z : Input → K} {dx : Motion K}

variable {j' : R L} {v' : Ten → L × L} {u' : Fin 2 → L} {w' : Levels → R L}
variable {dy : Levels → R K}


def constMap (σ : PowerSeries K →+* L) := σ.comp PowerSeries.C

def ray (σ : PowerSeries K →+* L) (f p : R K) : R L :=
  MvPolynomial.map (constMap σ) f + σ PowerSeries.X • MvPolynomial.map (constMap σ) p

theorem ray_expands (a : Function.Injective σ) (f p : R K) :
    Expansion (seriesArc a) f p (ray σ f p) := by
  intro i
  rw [ray,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_smul,Finsupp.add_apply,Finsupp.smul_apply,
    smul_eq_mul,coeff_map,coeff_map]
  have l := path_lead a (f.coeff i) (p.coeff i)
  rw [Normal.path,map_add,map_mul] at l
  exact l

theorem ray_developed (a : Function.Injective σ) (f p : R K) :
    Developed (seriesArc a) f p (ray σ f p) := by
  obtain ⟨d,v⟩ := developed _ (ray_expands a f p).coeffs
  have t := Deform.expansion_unique (ray_expands a f p) v.expand
  exact t.symm ▸ v

theorem ray_bound (σ : PowerSeries K →+* L) (h : f.totalDegree ≤ n)
    (l : p.totalDegree ≤ n) : (ray σ f p).totalDegree ≤ n :=
  (totalDegree_add _ _).trans (max_le ((map_degree _ _).trans h)
    ((totalDegree_smul_le _ _).trans ((map_degree _ _).trans l)))

theorem ray_short (σ : PowerSeries K →+* L) (h : Short n f) (l : Short n p) :
    Short n (ray σ f p) := by
  by_cases t : 2 < n
  · have aux (g : R K) (q : Short n g) : g.totalDegree ≤ n-3 := by
      rcases q with rfl|b
      · simp
      omega
    have v := ray_bound σ (aux f h) (aux p l)
    exact .inr (by omega)
  have zero (g : R K) (q : Short n g) : g = 0 := q.elim id (by omega)
  exact .inl (by simp [ray,zero _ h,zero _ l])

theorem ray_zero (σ : PowerSeries K →+* L) (f : R K) :
    ray σ f 0 = MvPolynomial.map (constMap σ) f := by simp [ray]

theorem ray_line (σ : PowerSeries K →+* L) (c : K) :
    ray σ (X 0) (C c) = X 0 + C (σ PowerSeries.X * constMap σ c) := by
  simp [ray,smul_eq_C_mul]

end
end EPI.Incidence.Coble.Smoothing
