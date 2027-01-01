import EPI.ValuedArcDifference

/-! A nondegenerate critical point has at most one lift as a critical point in any one residue class. The Hessian stays nondegenerate. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}

def Critical (u : Fin n → K) (f : H n K) := ∀ i, eval u (pderiv i f) = 0
def Singular (u : Fin n → K) (f : H n K) := eval u f = 0 ∧ Critical u f
def Nondeg (u : Fin n → K) (f : H n K) :=
  ∀ v, (∀ i, Image.diff u (pderiv i f) v = 0) → v = 0

theorem Critical.specialize (d : Critical U g) (t : Linked π f g) (l : At π u U) :
    Critical u f := fun i => specializes_zero ((t.partialAt i).val l) (d i)

theorem Singular.specialize (d : Singular U g) (t : Linked π f g) (l : At π u U) :
    Singular u f := ⟨specializes_zero (t.val l) d.1,d.2.specialize t l⟩

theorem Linked.diff (t : Linked π f g) (x : At π u U) (y : At π v V) :
    Related π (Image.diff u f v) (Image.diff U g V) :=
  Related.sum univ fun i _ => (y i).mul ((t.partialAt i).val x)

theorem Nondeg.generic (d : Nondeg u f) (l : Normalizes π) (t : Linked π f g) (x : At π u U) :
    Nondeg U g := by
  intro y h
  by_contra k
  obtain ⟨c,z,_,m,b⟩ := l y k
  apply m
  apply d
  intro i
  apply specializes_zero ((t.partialAt i).diff x b)
  change Image.diff U (pderiv i g) (c • y) = 0
  rw [map_smul,h,smul_zero]

theorem Nondeg.unique (d : Nondeg u f) (l : Normalizes π) (t : Linked π f g)
    (x : At π u U) (y : At π u W) (a : Critical U g) (b : Critical W g) : U = W := by
  by_contra k
  obtain ⟨v,c,r⟩ := secant l x y k
  exact r.nonzero (d _ fun i => r.vanishing (t.partialAt i) ((b i).trans (a i).symm))

theorem nondeg_of_split (t : SplitPolar p q) : Nondeg (markCoordinate p) q := by
  intro v h
  funext j
  obtain ⟨z,e⟩ := t.nonsingular.2 (LinearMap.proj j)
  change v j = 0
  change LinearMap.proj j (R:=K) v = 0
  rw [← e]
  change Image.diff (markCoordinate p) (direction z q) v = 0
  simp only [direction,Fin.sum_univ_two,diff_add,diff_mul,h,mul_zero]
  simp [Image.diff]

end
end EPI.Incidence.Coble.ValuedArc
