import EPI.SeamSplitBases

/-! A principal-open cover of the genuine reduced center obtained by excluding a finite set of points. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A : Type*} [Field K] [CommRing A]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

variable {D' : Expansion K 11} {E' : Expansion K 1} {z' ν' : Fin 2 → K} {x' y' a b : K}

variable {N : Frame K} {j : Fin 11}

open MvPolynomial

open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ValuedArc Image FastCurve
variable {w : Fin 2 → PowerSeries K} {p : K × K} {i : Fin 2} {m n : ℕ} {g : Plane K}

open SeamAffine
variable {bad : (Fin 2 → K) → Prop} {F G : Bin K}

variable {t : Bin K} {ρ : Bin K →+* A}

def Avoids (bad : (Fin 2 → K) → Prop) (t : Bin K) := ∀ z, bad z → eval z t = 0

theorem Basis.choose_open (q : Basis e D E bad) (r : ¬ bad z) :
    ∃ t, Avoids bad t ∧ eval z t ≠ 0 := by
  obtain ⟨u,h⟩ := q.few
  have k (j : Ten) : ∃ f : Bin K, eval z f ≠ 0 ∧ (bad (u j) → eval (u j) f = 0) := by
    by_cases b : bad (u j)
    · have d : z ≠ u j := fun a => r (a ▸ b)
      obtain ⟨i,g⟩ := Function.ne_iff.mp d
      refine ⟨X i-C (u j i),?_,fun _ => ?_⟩
      · rw [map_sub,eval_X,eval_C]
        exact sub_ne_zero.mpr g
      rw [map_sub,eval_X,eval_C,sub_self]
    exact ⟨1,by simp,fun a => (b a).elim⟩
  choose f d w using k
  refine ⟨∏ j, f j,fun x b => ?_,?_⟩
  · obtain ⟨j,rfl⟩ := h x b
    rw [map_prod]
    exact prod_eq_zero (mem_univ j) (w j b)
  rw [map_prod]
  exact prod_ne_zero_iff.mpr fun i _ => d i

def quotient (D : Expansion K 11) : Bin K →+* CenterRing D :=
  Ideal.Quotient.mk (Ideal.span {residualBase D})

abbrev Basic (D : Expansion K 11) (t : Bin K) := Localization.Away (quotient D t)

def basicMap (D : Expansion K 11) (t : Bin K) : Bin K →+* Basic D t :=
  (algebraMap (CenterRing D) (Basic D t)).comp (quotient D)

theorem center_zero (D : Expansion K 11) (t : Bin K) : basicMap D t (residualBase D) = 0 := by
  have b : quotient D (residualBase D) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [basicMap,RingHom.comp_apply,b,map_zero]

theorem basic_unit (D : Expansion K 11) (t : Bin K) : IsUnit (basicMap D t t) :=
  IsLocalization.Away.algebraMap_isUnit (quotient D t)
end
end EPI.Incidence.Coble.SplitSections
