import EPI.CobleSpecialization
import EPI.GeneralTen

/-! The projection bound for the geometric generic fiber of a marked affine family over an integral base, and for any marking attaining all the generic dimensions. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open BiranII Module EPIShared.ActualAtSitesMatrix EPIShared.MarkedRankOpen
variable {L : Type*} [Field L] {y : Ten → L × L}

variable {S : Type*} [CommRing S]

def fiber (r : S →+* K) (w : Ten → S × S) : Ten → K × K :=
  fun i => (r (w i).1, r (w i).2)

def evaluateFamily (w : Ten → S × S) : MvPolynomial (Ten × Bool) ℤ →+* S :=
  (MvPolynomial.eval (fun i => if i.2 then (w i.1).1 else (w i.1).2)).comp
    (MvPolynomial.map (Int.castRingHom S))

theorem specialize_fiber (w : Ten → S × S) (r : S →+* K) :
    specialize (fiber r w) = r.comp (evaluateFamily w) := by
  ext i
  · simp [specialize,evaluateFamily]
  rcases i with ⟨i,b⟩
  cases b <;> simp [specialize,evaluateFamily,components,fiber]

theorem marked_specializes (w : Ten → S × S) (r : S →+* K)
    (g : S →+* L) (i : Function.Injective g) :
    Specializes (fiber g w) (fiber r w) := by
  intro F h
  rw [specialize_fiber,RingHom.comp_apply,map_eq_zero_iff _ i] at h
  rw [specialize_fiber,RingHom.comp_apply,h,map_zero]

theorem geometric_generic [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (w : Ten → S × S) (r : S →+* K) (c : fiber r w = site (point e))
    (g : S →+* L) (i : Function.Injective g) : ProjectionBound (fiber g w) :=
  deformation_bound e (by rw [← c]; exact marked_specializes w r g i)

theorem very_general_bound (h : EPI.Ten.VeryGeneral y) : ProjectionBound y := by
  apply (sample_bound (embed ℂ)).transfer
  intro n d
  rw [h.minimum]
  exact genericDim_le _ _ _

theorem very_general_projection (h : EPI.Ten.VeryGeneral y) (s : Effective y a) :
    Cone (projection a) := (very_general_bound h s).cone

theorem ProjectionBound.no_root (p : ProjectionBound y) (r : Root a) : ¬Effective y a := by
  intro u
  have l : 0 ≤ norm (projection a) := by
    rcases (p u).cone with t|t
    · simp [t,norm,pair]
    exact t.2
  rw [projected_square,r.orth,r.neg] at l
  norm_num at l

end
end EPI.Incidence.Coble
