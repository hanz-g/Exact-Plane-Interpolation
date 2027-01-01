import EPIPaperISexticOnExceptional

/-! Uniform affine parametrization of the two coordinate axes, including the exact ideal of the closed immersion. -/
namespace EPI.Incidence.Coble.StrictLine
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image hiding pull
open EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom)
open EPI.Incidence.Coble.LineScheme (pull opposite)
open EPI.Incidence.Coble.FiberEquation (oldLine)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.MarkLine (Points)
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s}

variable (K : Type u) [Field K] (i : Fin 2)
def send : Polys K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun j => if j = i then 0 else Polynomial.X)

def pick : Polynomial K →ₐ[K] Polys K := Polynomial.aeval (X i.rev)

theorem send_X (j : Fin 2) : send K i (X j) =
    if j = i then 0 else Polynomial.X := MvPolynomial.aeval_X _ _

theorem retract : (send K i).comp (pick K i) = AlgHom.id K _ := by
  ext
  have h : i.rev ≠ i := by fin_cases i <;> decide
  rw [AlgHom.comp_apply,pick,Polynomial.aeval_X,send_X,ite_eq_right h]
  rfl

theorem onto : Function.Surjective (send K i) :=
  fun a => ⟨pick K i a,DFunLike.congr_fun (retract K i) a⟩

theorem ker :
    RingHom.ker (send K i).toRingHom = Ideal.span {X i} := by
  have e : (pick K i).comp (send K i) = MvPolynomial.aeval (R:=K)
      (fun j : Fin 2 => if j ∈ ({i} : Set (Fin 2))ᶜ then (X j : Polys K) else 0) := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [send_X,pick]
  have b : Function.Injective (pick K i).toRingHom :=
    Function.LeftInverse.injective (g:=send K i) fun x => DFunLike.congr_fun (retract K i) x
  rw [← RingHom.ker_comp_of_injective (send K i).toRingHom b]
  change RingHom.ker ((pick K i).comp (send K i)).toRingHom = _
  rw [e]
  have h := span_X_image_eq_ker_aeval_ite_mem (R:=K) ({i} : Set (Fin 2))
  rw [Set.image_singleton] at h
  exact h.symm

instance send_closed : IsClosedImmersion (pull (send K i)) :=
  IsClosedImmersion.spec_of_surjective _ (onto K i)

theorem send_ideal : (pull (send K i)).ker = Hypersurface.principal (X i) := by
  rw [LineScheme.pull,Scheme.Hom.ker_Spec_map,CommRingCat.hom_ofHom,ker]
  rfl

end
end EPI.Incidence.Coble.StrictLine
