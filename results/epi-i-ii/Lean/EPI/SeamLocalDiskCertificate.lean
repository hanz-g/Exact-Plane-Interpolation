import EPI.SeamLocalDiskChange

/-! A uniform relative coordinate on every split nilpotent thickening of each non-nodal point. -/
namespace EPI.Incidence.Coble.LocalDisk
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet EPI.Incidence.Coble.NodeLocal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {m : ℕ} {J : Bin A} {D : Fin (m+1) → Bin A}
variable {h u v : A}

variable {i : Fin 2} {t r : K} {s : A} {E : Fin (m+1) → Bin K}

variable {σ : A →+* B} {τ : B →+* K}

variable {T : Expansion K m} {φ : PowerSeries K →+* A} {ψ : PowerSeries K →+* B}

def residualBase (T : Expansion K m) := MvPolynomial.map PowerSeries.constantCoeff T.base
def residualRows (T : Expansion K m) := MvPolynomial.map PowerSeries.constantCoeff ∘ T.layer
def regular (T : Expansion K m) (z : Fin 2 → K) :=
  RegularAt z (residualBase T) (residualRows T)

def OldDisk (φ : PowerSeries K →+* A) (ρ : A →+* K) (T : Expansion K m) (z : Fin 2 → K) :=
  NodeLocal.Points ρ z (MvPolynomial.map φ T.base) (MvPolynomial.map φ ∘ T.layer) (φ PowerSeries.X)

def FiniteDisk (φ : PowerSeries K →+* A) (ρ : A →+* K) (T : Expansion K m)
    (z : Fin 2 → K) (t : K) :=
  FinitePoints ρ z t (MvPolynomial.map φ T.base) (MvPolynomial.map φ ∘ T.layer) (φ PowerSeries.X)

theorem flat_parameter (d : ρ.comp φ = PowerSeries.constantCoeff) : ρ (φ PowerSeries.X) = 0 :=
  (DFunLike.congr_fun d _).trans PowerSeries.constantCoeff_X

theorem base_rows (T : Expansion K m) (d : ρ.comp φ = PowerSeries.constantCoeff) :
    MvPolynomial.map ρ (MvPolynomial.map φ T.base) = residualBase T ∧
    MvPolynomial.map ρ ∘ (MvPolynomial.map φ ∘ T.layer) = residualRows T := by
  refine ⟨by rw [MvPolynomial.map_map,d];rfl,?_⟩
  funext i
  simp only [Function.comp_apply,MvPolynomial.map_map,d]
  rfl

theorem regular.at_finite (r : regular T z) (e : eval z (residualBase T) = 0) :
    ∃ i, ∀ t : K, atPair t 1 (fiberAt z (residualRows T)) = 0 →
    ∀ {ρ : A →+* K} {al : K →+* A} {φ : PowerSeries K →+* A},
      Thick ρ al → ρ.comp φ = PowerSeries.constantCoeff →
      Function.Bijective (fun p : FiniteDisk φ ρ T z t => baseProjection i p) := by
  obtain ⟨i,b⟩ := good_exists r.base e
  refine ⟨i,fun _ p _ _ _ l d => ?_⟩
  obtain ⟨f,g⟩ := base_rows T d
  exact finite_bijective l (flat_parameter d) (by rw [f];exact b) (by rw [g];exact r.finite e)
    (by rw [f];exact e) (by rw [g];exact p)

theorem regular.outside (r : regular T z) (u : eval z (residualBase T) ≠ 0)
    (p : eval z (residualRows T 0) = 0) :
    ∃ i, ∀ {ρ : A →+* K} {al : K →+* A} {φ : PowerSeries K →+* A},
      Thick ρ al → ρ.comp φ = PowerSeries.constantCoeff →
      Function.Bijective (fun q : OldDisk φ ρ T z => oldProjection i q) := by
  obtain ⟨i,b⟩ := good_exists r.leading p
  refine ⟨i,fun {_ _ _} l d => ?_⟩
  obtain ⟨f,g⟩ := base_rows T d
  have g₀ := congrFun g 0
  rw [← g₀] at p b
  exact old_bijective l (flat_parameter d) (by rw [f];exact u) p b

theorem regular.contact (r : regular T z) (e : eval z (residualBase T) = 0)
    (p : eval z (residualRows T 0) = 0) :
    AtContact PowerSeries.constantCoeff z T.base T.layer :=
  ⟨e,p,independent_iff.mpr (r.transverse e p)⟩

end
end EPI.Incidence.Coble.LocalDisk
