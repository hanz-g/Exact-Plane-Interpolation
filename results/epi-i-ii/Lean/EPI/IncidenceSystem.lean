import EPI.IncidenceTerms

/-! The affine chart of Part I, Lemma 2.2, with the eleven partner equations left in polynomial form. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

abbrev Index := Fin 33
abbrev Point (R : Type*) := Index → R

namespace Marked

abbrev E := Term Index

def v (i : Index) : E := Term.var i

def t (i : Fin 22) : E := v (Fin.natAdd 11 i)

def X (u : E) : E := v 0 + u*(v 1 + u*(v 2 + u*(v 3 + u*(u*u))))
def Y (u : E) : E := u*(16 + u*(8*v 7 + u*(4*v 6 + u*(2*v 5 + u*v 4))))
def Z (u : E) : E := u*(1 + u*(v 8 + u*(v 9 + u*v 10)))

/-- Branches in the row order used by Part I. The representatives
come first. The 11 parameters of their partners come last. -/
def node : Fin 9 → Fin 22 × Fin 22 :=
  ![(4,5),(6,7),(15,8),(17,9),(13,10),(12,21),(18,14),(19,11),(16,20)]

def det (P : E → E) (a b : E) := P a * Y b - P b * Y a

def cross (P : E → E) (i : Fin 9) : E :=
  det P (t (node i).1) (t (node i).2)

def orbit (i : Fin 11) : E := t (i.castAdd 11) * t (i.natAdd 11) - 2

/-- The first 22 equations are the original line and node equations.
The last eleven keep elimination of the partner explicit. -/
def system : Equations Index :=
  ![Y (t 0),Y (t 1),Y (t 2),Y (t 3),
    cross X 0,cross Z 0,cross X 1,cross Z 1,cross X 2,cross Z 2,
    cross X 3,cross Z 3,cross X 4,cross Z 4,cross X 5,cross Z 5,
    cross X 6,cross Z 6,cross X 7,cross Z 7,cross X 8,cross Z 8,
    orbit 0,orbit 1,orbit 2,orbit 3,orbit 4,orbit 5,orbit 6,orbit 7,orbit 8,orbit 9,orbit 10]

variable {R : Type*} [CommRing R]

def contact (x : Point R) (i : Fin 22) := x (Fin.natAdd 11 i)

abbrev jac (x : Point R) := slope system x x

theorem line_eq {x : Point R} (h : value system x = 0) (i : Fin 4) :
    Term.atPoint x (Y (t (i.castAdd 18))) = 0 := by
  have u := congrFun h (i.castAdd 29)
  fin_cases i <;> exact u

theorem cross_eq {x : Point R} (h : value system x = 0) (i : Fin 9) :
    Term.atPoint x (cross X i) = 0 ∧ Term.atPoint x (cross Z i) = 0 := by
  have u := congrFun h (⟨4+2*i.val,by omega⟩ : Index)
  have v := congrFun h (⟨5+2*i.val,by omega⟩ : Index)
  fin_cases i <;> exact ⟨u,v⟩

theorem orbit_eq {x : Point R} (h : value system x = 0) (i : Fin 11) :
    contact x (i.castAdd 11) * contact x (i.natAdd 11) = 2 := by
  have u := congrFun h (Fin.natAdd 22 i)
  apply sub_eq_zero.mp
  fin_cases i <;> exact u

end Marked

end
end EPI.Incidence
