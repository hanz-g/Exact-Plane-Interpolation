import EPI.SeamLocalDiskThird

/-! Both additional charts carry integral expansions for the two actual members, chosen over identical base equations. -/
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
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

variable {S : Expansion K 11} {L₀ : Expansion K 1}
variable {g₁ f₁ : Bin (PowerSeries K)} {q₁ : Bin (Geometric K)}
variable {T : FastContacts.Family e v q}

variable {P : Fin 2 → Geometric K} {s : Bin (Geometric K)}
variable {N : SlowContacts.Atlas T s}

structure Extra (e : FieldOfDefinition →+* K) (q s : Bin (Geometric K)) (F : H 3 K)
    (W : Levels → Bin K) where
  affineFast : Expansion K 11
  middleFast : Expansion K 11
  affineSlow : Expansion K 1
  middleSlow : Expansion K 1
  main : Realizes affineFast (affine F) W q
  third : Realizes middleFast (middle K F) (middleLayers W) (middleCurve 67 q)
  mainSlow : SlowContacts.Matches affineFast 1 s affineSlow
  thirdSlow : SlowContacts.Matches middleFast 1 (middleCurve 6 s) middleSlow

theorem extensions (l : Equation (point e) F)
    (k : Center (point e) (affine F) u W G₀)
    (p : Solution (base (point e) (affine F) u W G₀) y)
    (j : Linked (standard K) (affine F) s) :
    Nonempty (Extra e (fastForm (genericMap K) y) s F W) := by
  obtain ⟨a,b⟩ := main_expansion k p
  obtain ⟨w,d⟩ := middle_expansion l k p
  have h := j.forms 6
  rw [recover_form l.degree] at h
  have r : Linked (standard K) (1 * specialBase a) s := by
    rw [one_mul,specialBase,b.1]
    exact j
  have t : Linked (standard K) (1 * specialBase w) (middleCurve 6 s) := by
    rw [one_mul,specialBase,d.1]
    exact middle_link h
  obtain ⟨c,o⟩ := SlowContacts.along r
  obtain ⟨f,g⟩ := SlowContacts.along t
  exact ⟨⟨a,w,c,f,b,d,o,g⟩⟩

theorem regular_of_realizes {V : Levels → Bin K}
    (a : Realizes S g V q) (h : RegularAt z g V) : regular S z := by
  have d : residualRows S = V := funext a.2.1
  rw [regular,residualBase,a.1,d]
  exact h

end
end EPI.Incidence.Coble.LocalDisk
