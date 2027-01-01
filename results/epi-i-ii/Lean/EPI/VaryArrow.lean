import EPI.VaryNormalize

/-! The endpoint velocities of a directional derivative form a square linear system. Its entries and target specialize even when both the curve and the parameters move. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}


variable {F : H 3 K} {F' : H 3 L}

variable {u : FamilyMarks x} {v : Ten → K × K}

open EPI.Leading
variable {U : Fin 2 → K} {U' : Fin 2 → L}


def endpointsMap (x : Point K) (j : R K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) where
  toFun u := ![2*x 0^5*atStart (top 1 (directional j u)),
    atEnd x (top 1 (directional j u))]
  map_add' a b := by
    funext i
    fin_cases i <;> simp [atStart,atEnd,mul_add]
  map_smul' c a := by
    funext i
    fin_cases i <;> simp [atStart,atEnd,smul_eq_mul]
    ring

def values (x : Point K) : Fin 2 → K := ![-(pairs x ^ 2),-1]

theorem endpoints_eq (b : Aligned x (direction U j)) : endpointsMap x j U = values x := by
  funext i
  fin_cases i
  · exact b.start
  exact b.finish

theorem derivative_rel (h : Coeff π f f') (i : Fin 2) :
    Coeff π (pderiv i f) (pderiv i f') := by
  obtain ⟨G,rfl,rfl⟩ := poly_to h
  rw [pderiv_map,pderiv_map]
  exact poly_from π _

theorem directional_rel (h : Coeff π f f') (v : ∀ i, Related π (U i) (U' i)) :
    Coeff π (direction U f) (direction U' f') :=
  (polynomialLink π).toLink.sum univ fun i _ =>
    (polynomialLink π).mul (Coeff.constant (v i)) (derivative_rel h i)

theorem ChartPair.ends (t : ChartPair π x x') (h : Coeff π j j')
    (v : ∀ i, Related π (U i) (U' i)) (i : Fin 2) :
    Related π (endpointsMap x j U i) (endpointsMap x' j' U' i) := by
  have l := (directional_rel h v).top_pair 1
  fin_cases i
  · have a : Related π (2:K) (2:L) := by simpa using Related.nat π 2
    have b : Related π (16:K) (16:L) := by simpa using Related.nat π 16
    refine (a.mul ((t 0).pow 5)).mul (l.eval_pair (x:=![16,1]) (y:=![16,1]) ?_)
    intro r
    fin_cases r
    · exact b
    exact Related.one π
  apply l.eval_pair (x:=![x 4,0]) (y:=![x' 4,0])
  intro r
  fin_cases r
  · exact t 4
  exact Related.zero π

theorem ChartPair.values (t : ChartPair π x x') (i : Fin 2) :
    Related π (Deform.values x i) (Deform.values x' i) := by
  obtain ⟨z,rfl,rfl⟩ := t.base
  fin_cases i
  · refine ⟨-(pairs z ^ 2),?_,?_⟩ <;> simp [Deform.values,pairs,Marked.contact]
  refine ⟨-1,?_,?_⟩ <;> simp [Deform.values]

end
end EPI.Incidence.Coble.Deform
