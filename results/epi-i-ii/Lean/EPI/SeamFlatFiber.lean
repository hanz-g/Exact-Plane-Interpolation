import EPI.SeamFlatEquations

/-! Both tests can be certified by one base polynomial dividing the two residual equations at the seam. -/
namespace EPI.Incidence.Coble.SeamFlat
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

theorem space_old (S : Expansion K m) :
    residue K (space .old S) = C (residualBase S) * X := by
  have x : residue K X = X := Polynomial.map_X _
  rw [space,map_sub,map_mul,residue_constant,x,(specializes K).parameter,sub_zero]
  rfl

theorem space_bridge (S : Expansion K m) :
    residue K (space .bridge S) = -C (residualBase S) := by
  rw [space,map_sub,map_mul,(specializes K).parameter,zero_mul,zero_sub,residue_constant]
  rfl

theorem surface_ne (k : residualBase S ≠ 0) (i : Face) : residue K (space i S) ≠ 0 := by
  cases i
  · rw [space_old]
    exact mul_ne_zero (C_ne_zero.mpr k) X_ne_zero
  rw [space_bridge]
  exact neg_ne_zero.mpr (C_ne_zero.mpr k)

theorem divisor_spec (i : Face) (S : Expansion K m) :
    residue K (divisor i S) = chartForm i (residualRows S) :=
  chart_map i S.layer _

theorem row_ne (k : regular S z) : residualRows S 0 ≠ 0 := by
  intro t
  have h := k.leading
  rw [t] at h
  exact h ⟨map_zero _,fun _ => by simp⟩

def denominator (d : Bin K) : Ambient K := C (liftPlane d)

theorem denominator_spec (d : Bin K) : residue K (denominator d) = C d := by
  rw [denominator,residue_constant,liftPlane_spec]

structure Guard (S : Expansion K m) (d : Bin K) : Prop where
  base : d ∣ residualBase S
  leading : d ∣ residualRows S 0
  test : ∀ i, DivisorTest (residue K (space i S)) (residue K (divisor i S)) (C d)
end
end EPI.Incidence.Coble.SeamFlat
