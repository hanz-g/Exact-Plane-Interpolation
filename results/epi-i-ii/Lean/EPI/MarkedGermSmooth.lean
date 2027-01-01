import EPI.MarkedGermJacobian

/-! Infinitesimal lifting for each incidence and for their intersection in a fixed projective frame. The unused section may be kept as an auxiliary variable. -/
namespace EPI.Incidence.Coble.Germ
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
variable {dx : Motion K} {τ : Fin 4 ↪ Ten}
variable {v' : Ten → L × L} {f' p' : R L}
variable {Z V : Variables → K} {H : Chart}

open Deform

variable {g₀ : R K} {i : Column n} {Y : Values K a}

variable {ρ : A →+* K} {al : K →+* A} {I : Ideal A}
variable {W : Variables → A}

inductive Branches where
  | both
  | onlyFast
  | onlySlow
  deriving DecidableEq

def selected (s : Branches) : Conditions → Prop :=
  Sum.elim (fun _ => s ≠ .onlySlow) (Sum.elim (fun _ => s ≠ .onlyFast) (fun _ => True))

def OnLocus (H : Chart) (s : Branches) (al : K →+* A) (Z : Variables → K) (W : Variables → A) :=
  ∀ i, selected s i → read H W i = al (read H Z i)

def Approx (H : Chart) (s : Branches) (al : K →+* A) (Z : Variables → K) (W : Variables → A)
    (I : Ideal A) :=
  ∀ i, selected s i → al (read H Z i) - read H W i ∈ I

theorem smooth (a : Function.Surjective (derivative H Z))
    (r : IsNilpotent (RingHom.ker ρ)) (p : ∀ z, ρ (al z) = z) (b : ρ ∘ W = Z)
    (s : Branches) (h : I ≤ RingHom.ker ρ) (k : Approx H s al Z W I) :
    ∃ W', Implicit.Close I W' W ∧ OnLocus H s al Z W' := by
  classical
  let Y := fun i => if selected s i then al (read H Z i) else read H W i
  have q : Implicit.Close I Y (Implicit.run (equations H) 0 W) := by
    rw [evaluate]
    intro i
    dsimp [Y]
    split
    · exact k i ‹_›
    simp
  obtain ⟨W',l,t⟩ := Implicit.artin_lift p r a h b q
  rw [evaluate] at t
  exact ⟨W',l,fun i g => by rw [t];exact ite_eq_left g⟩

theorem actual_loci {s : Branches} (a : f ∈ sections v fast) (b : p ∈ sections v slow) :
    OnLocus H s al (coordinates v f p) W ↔
      (s ≠ .onlySlow → Smoothing.tests fast (marksOf W) (fastOf W) = 0) ∧
      (s ≠ .onlyFast → Smoothing.tests slow (marksOf W) (slowOf W) = 0) ∧
      (∀ i, W (H.fixed i) = al (coordinates v f p (H.fixed i))) := by
  have r : read H (coordinates v f p) =
      Sum.elim (0 : FRow → K) (Sum.elim (0 : SRow → K) (coordinates v f p ∘ H.fixed)) := by
    rw [read,fast_coordinates _ _ (mem_sections.mp a).1,
      slow_coordinates _ _ (mem_sections.mp b).1,marks_coordinates,tests_zero a,tests_zero b]
  rw [OnLocus,r]
  constructor
  · intro t
    refine ⟨fun d => funext fun i => ?_,fun d => funext fun i => ?_,fun i => t (.inr (.inr i)) trivial⟩
    · exact (t (.inl i) d).trans (map_zero _)
    exact (t (.inr (.inl i)) d).trans (map_zero _)
  rintro ⟨l,u,g⟩ (i|i|i) d
  · exact (congrFun (l d) i).trans (map_zero _).symm
  · exact (congrFun (u d) i).trans (map_zero _).symm
  exact g i

end
end EPI.Incidence.Coble.Germ
