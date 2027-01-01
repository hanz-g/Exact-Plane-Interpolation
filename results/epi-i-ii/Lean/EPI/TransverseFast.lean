import EPI.TransverseInfinitesimal

/-! Lift every fast jet prescription while keeping all thirty sextic rows zero to first order. -/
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

def Realize (v : Ten → K × K) (a : Div) (f : R K) (dx : Motion K)
    (b : Values K a) := ∃ p : R K, p.totalDegree ≤ a.1.toNat ∧ changeTest v a f p dx = b

def oldMotion (X₀ z : Input → K) := velocity (decode (vary X₀ z)).sites

theorem same_nine (h : K) (X₀ z : Input → K) (i : Ten) (t : i ≠ 0) :
    assembleMotion h X₀ z i = oldMotion X₀ z i := by
  funext k
  simp only [assembleMotion,velocity,actualSites,Function.update_of_ne t,oldMotion]

theorem read_sextic {Y : SexticRows → K}
    (a : Smoothing.tests J (decode (vary X₀ z)).sites (decode (vary X₀ z)).sextic = eps ∘ Y) :
    Realize (decode X₀).sites J (decode X₀).sextic (oldMotion X₀ z) Y := by
  refine ⟨(dual K (decode (vary X₀ z)).sextic).snd,
    (dual_degree _).trans (raw_bound _).degree,funext fun i => ?_⟩
  have k := congrArg TrivSqZeroExt.snd (congrFun a i)
  rw [tests_read] at k
  rw [← decode_residue X₀ z]
  exact k

theorem fast_onto (o : Onto h₀ X₀) (n : h₀ ≠ 0) (y : Values K fast) :
    ∃ z, Realize (decode X₀).sites J (decode X₀).sextic (oldMotion X₀ z) 0 ∧
      Realize (actualSites (decode X₀) h₀) fast (sectionAt (decode X₀) h₀)
        (assembleMotion h₀ X₀ z) y := by
  let b := (h₀^11)⁻¹ • y
  obtain ⟨d,r⟩ := request_aux b
  obtain ⟨z,t⟩ := o d
  rw [← r] at t
  have k := raw_bound (vary X₀ z)
  refine ⟨z,read_sextic (funext fun i => congrFun t (.inl (.inl i))),
    _,fastChange_degree h₀ X₀ z,funext fun i => ?_⟩
  rw [← actual_read,prescribed_jets k.origin (aux_initial k) t,last_slope]
  exact congrFun (smul_inv_smul₀ (pow_ne_zero 11 n) y) i

end
end EPI.Incidence.Coble.Transverse
