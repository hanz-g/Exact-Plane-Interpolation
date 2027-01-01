import EPI.IncidenceDirections
import EPI.IncidencePaths

/-! The homogeneous sextics and the two affine charts of the normalization. Explicit derivatives include the reverse chart at infinity. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

variable {R : Type*} [CommRing R]

def binaryX (x : Point R) (s t : R) :=
  x 0*t^6+x 1*s*t^5+x 2*s^2*t^4+x 3*s^3*t^3+s^6
def binaryY (x : Point R) (s t : R) :=
  16*s*t^5+8*x 7*s^2*t^4+4*x 6*s^3*t^3+2*x 5*s^4*t^2+x 4*s^5*t
def binaryZ (x : Point R) (s t : R) :=
  s*t^5+x 8*s^2*t^4+x 9*s^3*t^3+x 10*s^4*t^2

def triple (x : Point R) (s t : R) : Fin 3 → R :=
  ![binaryX x s t,binaryY x s t,binaryZ x s t]

theorem homogeneous (x : Point R) (s t a : R) :
    triple x (a*s) (a*t) = a^6 • triple x s t := by
  funext i
  fin_cases i <;> simp [triple,binaryX,binaryY,binaryZ] <;> ring

def onLine (x : Point R) (s : R) := triple x s 1

theorem evaluate (x : Point R) (a : E) :
    onLine x (Term.atPoint x a) =
      ![Term.atPoint x (X a),Term.atPoint x (Y a),Term.atPoint x (Z a)] := by
  have p : Term.atPoint x (X a) =
      x 0 + Term.atPoint x a*(x 1 + Term.atPoint x a*(x 2 +
        Term.atPoint x a*(x 3 + Term.atPoint x a*(Term.atPoint x a*Term.atPoint x a)))) := rfl
  have q : Term.atPoint x (Y a) =
      Term.atPoint x a*(16 + Term.atPoint x a*(8*x 7 + Term.atPoint x a*(4*x 6 +
        Term.atPoint x a*(2*x 5 + Term.atPoint x a*x 4)))) := rfl
  have r : Term.atPoint x (Z a) =
      Term.atPoint x a*((↑(1:ℕ):R)+Term.atPoint x a*(x 8+Term.atPoint x a*
        (x 9+Term.atPoint x a*x 10))) := rfl
  rw [p,q,r]
  funext i
  fin_cases i <;> simp [onLine,triple,binaryX,binaryY,binaryZ] <;> ring

theorem endpoints (x : Point R) :
    triple x 0 1 = ![x 0,0,0] ∧ triple x 1 0 = ![1,0,0] := by
  constructor <;> funext i <;> fin_cases i <;> simp [triple,binaryX,binaryY,binaryZ]

def dTriple (x : Point R) (s t v w : R) : Fin 3 → R :=
  fun i => (triple (fun j => jet (x j) 0) (jet s v) (jet t w) i).snd

theorem tangent_at_endpoints (x : Point R) :
    dTriple x 0 1 1 0 = ![x 1,16,1] ∧ dTriple x 1 0 0 1 = ![0,x 4,0] := by
  have a : (16 : D R).fst = 16 := rfl
  constructor <;> funext i <;> fin_cases i <;>
    simp [a,dTriple,triple,binaryX,binaryY,binaryZ,TrivSqZeroExt.snd_pow,smul_eq_mul]

theorem tangent_at (x : Point R) (a : E) :
    dTriple x (Term.atPoint x a) 1 1 0 =
      ![Term.atPoint x (derivX a),Term.atPoint x (derivY a),Term.atPoint x (derivZ a)] := by
  let u := Term.atPoint x a
  have p : Term.atPoint x (derivX a) =
    x 1 + u*(2*x 2 + u*(3*x 3 + u*(u*(6*u)))) := rfl
  have q : Term.atPoint x (derivY a) =
    16 + u*(16*x 7 + u*(12*x 6 + u*(8*x 5 + u*(5*x 4)))) := rfl
  have r : Term.atPoint x (derivZ a) =
    (↑(1:ℕ):R) + u*(2*x 8 + u*(3*x 9 + u*(4*x 10))) := rfl
  have b : (16 : D R).fst = 16 := rfl
  have c : (8 : D R).fst = 8 := rfl
  have d : (4 : D R).fst = 4 := rfl
  have e : (2 : D R).fst = 2 := rfl
  have b' : (16 : D R).snd = 0 := rfl
  have c' : (8 : D R).snd = 0 := rfl
  have d' : (4 : D R).snd = 0 := rfl
  have e' : (2 : D R).snd = 0 := rfl
  rw [p,q,r]
  funext i
  fin_cases i <;>
    simp [u,b,c,d,e,b',c',d',e',dTriple,triple,binaryX,binaryY,binaryZ,TrivSqZeroExt.snd_pow,smul_eq_mul] <;>
    ring

end Marked

end
end EPI.Incidence
