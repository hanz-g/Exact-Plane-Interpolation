import EPI.NormalArcKernel
import EPI.NormalArcStrict

/-! Realization of the first-order normal test by a motion of just one node, using actual decic lifts over the power-series arc. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

variable {d m n : ℕ} {P : K × K} {Q : L × L} {U : Vec K}

variable {σ : PowerSeries K →+* L}

variable {u : Motion K} {x dx : K} {h : Function.Injective σ}
open EPIShared.ActualAtSitesMatrix Module

variable {j ℓ : R K} {F : H 3 K}

variable [CharZero K] [IsAlgClosed K] {A : Arc p}

theorem test_of_line (h : Function.Injective σ) (t : FixedNine u)
    (b : Actual (site (point e)) J j) (a : Balanced (point e) (initialLine (site (point e)) j u)) :
    Test (point e) j u := by
  have m := line_motion h (site (point e)) u
  obtain ⟨_,s,y,r⟩ := impose (by rw [two_sections e σ t];decide)
  obtain ⟨_,_,_,k⟩ := coupled_of_balanced m b (fun _ c => by rwa [correct_gradient t b c]) y r
  obtain ⟨f,d⟩ := probe_exists e
  obtain ⟨_,v,l⟩ := (k.normal m.marks _ _ _ b d.1 d.2 (quadratic_hom _ _)).mpr ⟨0,1,rfl⟩
  exact ⟨initial_transverse t b a,f,d,developed_lift m l v⟩

theorem single_motion (e : FieldOfDefinition →+* K) (z : Equation (point e) F) :
    ∃ u, FixedNine u ∧ initialLine (site (point e)) (affine F) u = tangent (point e) ∧
      Test (point e) (affine F) u := by
  obtain ⟨u,y,b⟩ := velocity_choice e z
  refine ⟨u,y,b,test_of_line (laurent_inj K) y (affine_sextic e z).1 ?_⟩
  rw [b]
  exact tangent_balanced e

end
end EPI.Incidence.Coble.Normal
