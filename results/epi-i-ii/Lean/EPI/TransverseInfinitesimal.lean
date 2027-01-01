import EPI.TransverseRead

/-! Encode an arbitrary collection of fast jets in the infinitesimal part of the last row, and zero in every constant part. -/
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
variable {Q : Bin A} {W G : Levels → Bin A}
variable {D₀ : Ten → Bin A}
open Deform
variable {p' : Bin (D K)}

def insertion (y : Values K fast) (i : Ten) :=
  C (eps (1:K)) * MvPolynomial.map (TrivSqZeroExt.inlHom K K) (inflate (ordersOf fast) y i)

theorem insertion_coeff (y : Values K fast) (i : Ten) (d) :
    (insertion y i).coeff d = eps ((inflate (ordersOf fast) y i).coeff d) := by
  rw [insertion,coeff_C_mul,coeff_map,mul_comm,scale_eps]
  exact congrArg eps (mul_one _)

theorem last_first (y : Values K fast) (i : Ten) (j : Levels) (d) :
    ((terminal (insertion y i) j).coeff d).fst = 0 := by
  by_cases t : j = Fin.last 11
  · subst j
    rw [terminal,Pi.single_eq_same,insertion_coeff]
    rfl
  rw [terminal,Pi.single_eq_of_ne t]
  rfl

theorem request_aux (y : Values K fast) :
    ∃ u : Output → K, prescription (insertion y) = eps ∘ u := by
  refine ⟨fun i => (prescription (insertion y) i).snd,funext fun i => TrivSqZeroExt.ext ?_ rfl⟩
  rcases i with (k|⟨j,i,r⟩)|⟨j,r⟩
  · rfl
  · exact last_first y i j.succ _
  exact last_first y 0 j _

theorem last_slope (h : K) (y : Values K fast) (k : Row (ordersOf fast)) :
    ((insertion y k.1 * C (jet h 0) ^ 11).coeff (slot k.2)).snd = h^11 * y k := by
  rw [← map_pow,mul_comm,coeff_C_mul,insertion_coeff,scale_eps]
  have v : (inflate (ordersOf fast) y k.1).coeff (slot k.2) = y k :=
    congrFun (extract_inflate _ _) k
  rw [v]
  have a : (jet h 0 ^ 11).fst = h^11 := map_pow (residue K) (jet h 0) _
  rw [a];rfl

end
end EPI.Incidence.Coble.Transverse
