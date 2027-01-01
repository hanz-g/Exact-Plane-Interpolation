import EPI.FastCurveShape

/-! The degree and the first multiplicity cannot drop. The lost orders at the remaining points partition the nine nodes. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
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
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {S : Finset (Fin 9)} {δ : ℕ}

theorem distributions (q : fast = a+a') (l : m+n = 11)
    (b : (m • J).1 ≤ a.1 ∧ ∀ i, a.2 i ≤ (m • J).2 i)
    (k : (systemClass 1 1 0 + n • J).1 ≤ a'.1 ∧
      ∀ i, a'.2 i ≤ (systemClass 1 1 0 + n • J).2 i) :
    ∃ S : Finset (Fin 9), Shape a m 0 S ∧ Shape a' n 1 Sᶜ := by
  have d : (67:ℤ) = a.1 + a'.1 := congrArg Prod.fst q
  have f : (23:ℤ) = a.2 0 + a'.2 0 := congrArg (fun z => z.2 0) q
  simp [J,systemClass] at b k
  let S := univ.filter fun i : Fin 9 => a.2 (indexOf i) ≠ 2*(m:ℤ)
  have p (i : Fin 9) : a.2 (indexOf i) = 2*(m:ℤ) - (if i ∈ S then 1 else 0) ∧
      a'.2 (indexOf i) = 2*(n:ℤ) - (if i ∈ Sᶜ then 1 else 0) := by
    have t : fast.2 (indexOf i) = a.2 (indexOf i) + a'.2 (indexOf i) :=
      congrArg (fun z => z.2 (indexOf i)) q
    have r := b.2 (indexOf i)
    have s := k.2 (indexOf i)
    simp [fast,systemClass,index_ne] at s t
    simp only [S,mem_compl,mem_filter,mem_univ,true_and,ne_eq]
    split_ifs <;> omega
  have r := b.2 0
  have s := k.2 0
  simp only [ite_true] at s
  refine ⟨S,⟨?_,?_,fun i => (p i).1⟩,⟨?_,?_,fun i => (p i).2⟩⟩ <;> push_cast <;> omega

theorem distribute (h : MarkedPair π v v') (q : fast = a+a') (g : Effective v' a)
    (d : Effective v' a') (l : m+n = 11) (t : Actual v J j)
    (r : Actual v (systemClass 1 1 0) (X 0))
    (s : SpecializesTo π v' a (j ^ m)) (k : SpecializesTo π v' a' (X 0 * j ^ n)) :
    ∃ S : Finset (Fin 9), Shape a m 0 S ∧ Shape a' n 1 Sᶜ :=
  distributions q l (special_bound h s g (t.power _))
    (special_bound h k d (r.mul (t.power _)))

end
end EPI.Incidence.Coble.FastCurve
