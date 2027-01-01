import EPI.SeamMixedIdentity

/-! The mixed coordinates over arbitrary coefficient algebras, including infinitesimal points. -/
namespace EPI.Incidence.Coble.MixedInverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet Image MvPolynomial
open EPI.Incidence.Coble.NormalBase
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {e : FieldOfDefinition →+* K} {x : Point K} {j : Ten} {n : Node}
variable {p : K × K} {F G : H 3 K} {d : ℕ} {Q : Quartics (point e)}
variable {u v w : Fin 2 → A} {P R : Fin 3 → A} {a b c : A} {i k : Fin 2}

def plane (e : FieldOfDefinition →+* K) (u : Fin 2 → A) (k : Fin 3) :=
  aeval u (Image.V (point e) k)
def heading (e : FieldOfDefinition →+* K) (j : Ten) (u : Fin 2 → A) (i : Fin 2) :=
  aeval u (NormalBase.numerator e j i)
def weight (e : FieldOfDefinition →+* K) (j : Ten) (u : Fin 2 → A) :=
  aeval u (remainder (point e) (ordered j))
def entry (e : FieldOfDefinition →+* K) (j : Ten) (i : Fin 2) (u : Fin 2 → A) :=
  MixedInverse.weight e j u * u i ^ 4

theorem compose (e : FieldOfDefinition →+* K) (u : Fin 2 → A) (F : H 3 K) :
    aeval u (aeval (Image.V (point e)) F) = aeval (plane e u) F := by
  have t : (aeval (R:=K) u).comp (aeval (Image.V (point e))) = aeval (plane e u) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  exact DFunLike.congr_fun t F

theorem recovered (Q : Quartics (point e)) (u : Fin 2 → A) (j : Ten) (i k : Fin 2) :
    (chosen Q j i k).apply (plane e u) (heading e j u) = weight e j u * u i ^ 3 * u k := by
  have t := congrArg (aeval u) (cancelled Q j i k)
  rw [Mixed.apply,map_add,map_mul,map_mul,compose,compose,map_mul,map_mul,map_pow,aeval_X,aeval_X] at t
  exact t

theorem recovered_diag (Q : Quartics (point e)) (u : Fin 2 → A) (j : Ten) (i : Fin 2) :
    (chosen Q j i i).apply (plane e u) (heading e j u) = entry e j i u := by
  rw [recovered,entry,pow_succ _ 3,mul_assoc]
end
end EPI.Incidence.Coble.MixedInverse
