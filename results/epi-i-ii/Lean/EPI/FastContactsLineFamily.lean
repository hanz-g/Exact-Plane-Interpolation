import EPI.FastContactsFour

/-! An integral expansion for the actual degree-67 member on the common chart of the residual points. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

def lastLayers (W : Levels → Bin K) := lastPlane K ∘ sheets W

theorem last_stack (F : H 3 K) (U : Levels → H 3 K) (a : K) :
    lastPlane K (stack F a U) =
      stack (lastPlane K F) a (lastPlane K ∘ U) := by
  simp only [stack,eval_poly,map_sum,map_mul,map_pow,last_C,Function.comp_apply]

def lineCurve (q : Bin (Geometric K)) := lastPlane (Geometric K) (ValuedArc.form 67 q)

theorem plane_family (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (k : Center (point e) (affine F) u W G₀)
    (p : Solution (base (point e) (affine F) u W G₀) y) :
    ∃ t, Realizes t (lastPlane K F) (lastLayers W) (lineCurve (fastForm (genericMap K) y)) := by
  have r := p.lifted k (generic_inj K)
  have h := (of_coeff r.special).forms 6
  rw [recover_form l.degree] at h
  refine realize_stack (last_link h) (fun j => last_link (sheet_link r.plane j)) ?_
  have d : Smoothing.Bounded (generic (genericMap K) y) := decode_bound (genericMap K ∘ y)
  rw [lineCurve,fastForm,form_stack d.degree _ d.layers,last_stack]
  rfl

end
end EPI.Incidence.Coble.FastContacts
