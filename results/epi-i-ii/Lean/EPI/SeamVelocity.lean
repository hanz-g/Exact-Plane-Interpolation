import EPI.SeamConcurrent

/-! Only the normal velocity matters. Moving the last nine points along a family carrying a sextic preserves the first-order test. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

variable {w r g₀ g₁ : Levels → R K}

variable {G : Fin (m+1) → R K} {g' : Fin (m+1) → A}

variable {P₀ : K × K} {h : K}

open EPI.Incidence.Coble.Torsion
variable {L S : Type*} [Field L] [CommRing S] {π : Place S K L}
    {v' : Ten → L × L} {j' f' : R L} {P' : L × L} {h' : L}
    {W' G' : Fin (m+1) → R L}

open EPI.Incidence.Coble.Normal
variable {w' g'' : Levels → R L} {u₀ u₁ : Motion K} {U : Fin 2 → K} {arc : Arc π}

theorem normal_zero (t : Lift v J j u₀) : normal v j u₀ = 0 := (lift_iff.mp t)

variable [CharZero K] [IsAlgClosed K]

theorem test_congr (b : j ∈ sections (site (point e)) J)
    (l : normal (site (point e)) j u₀ = normal (site (point e)) j u₁)
    (t : Test (point e) j u₀) : Test (point e) j u₁ := by
  obtain ⟨f,q,h⟩ := t.matched
  refine ⟨by rw [sextic_iff,← l,← sextic_iff];exact t.transverse, f,q,?_⟩
  obtain ⟨D,r⟩ := full_pairing e
  have a := congrArg D l
  rw [normal,LinearMap.comp_apply,LinearMap.comp_apply,r,r] at a
  rw [decic_iff e b (g:=⟨f,q.1⟩),← a]
  exact (decic_iff e b (g:=⟨f,q.1⟩)).mp h

theorem test_shift (b : Actual (site (point e)) J j)
    (z : Lift (site (point e)) J j u₀) (t : Aligned (point e) (direction U j)) :
    Test (point e) j (u₀ + Pi.single 0 U) := by
  apply test_congr (u₀:=Pi.single 0 U) b.mem
  · rw [map_add,normal_zero z,zero_add]
  apply test_of_line (laurent_inj K) (fun i d => Pi.single_eq_of_ne d _) b
  rw [initialLine,Pi.single_eq_same,first_site,unshift]
  exact t.balanced

theorem test_old (b : Actual (site (point e)) J j)
    (l : ArcMotion arc (site (point e)) v' u₀) (a : Coeff π j j') (c : j' ∈ sections v' J)
    (t : Aligned (point e) (direction U j)) :
    Test (point e) j (u₀ + Pi.single 0 U) :=
  test_shift b (developed_lift l a c) t

end
end EPI.Incidence.Coble.Seam
