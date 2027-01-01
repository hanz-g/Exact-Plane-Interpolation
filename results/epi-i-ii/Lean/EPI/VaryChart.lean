import EPI.VaryDescent

/-! Both normalization coordinates and all finite branch factors admit integral representatives. The same argument covers the closed fiber even if some coefficients vanish there. -/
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

variable {a b : Rat K} {a' b' : Rat L}


def ChartPair (π : Place S K L) (x : Point K) (x' : Point L) := ∀ j, Related π (x j) (x' j)

theorem ChartPair.base (t : ChartPair π x x') :
    ∃ u : Point S, π.special ∘ u = x ∧ π.generic ∘ u = x' := by
  choose u l r using t
  exact ⟨u,funext l,funext r⟩

theorem poly_from (π : Place S K L) (F : Bin S) :
    Coeff π (MvPolynomial.map π.special F) (MvPolynomial.map π.generic F) := by
  intro i
  rw [coeff_map,coeff_map]
  exact ⟨_,rfl,rfl⟩

theorem poly_to (t : Coeff π f f') :
    ∃ F : Bin S, MvPolynomial.map π.special F = f ∧ MvPolynomial.map π.generic F = f' := by
  obtain ⟨F,rfl⟩ := coefficients_base t
  refine ⟨F,?_,rfl⟩
  ext i
  exact (poly_from π F i).unique (t i)

def coordinates {A : Type*} [CommRing A] (x : Point A) :=
  Marked.triple (fun j => C (x j) : Point (Bin A)) (X 0) (X 1)

theorem coordinates_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (x : Point A) (i : Fin 3) :
    MvPolynomial.map φ (coordinates x i) = coordinates (φ ∘ x) i := by
  fin_cases i <;> simp [coordinates,triple,binaryX,binaryY,binaryZ,map_ofNat]

theorem ChartPair.coord (t : ChartPair π x x') (i : Fin 3) : Coeff π (V x i) (V x' i) := by
  obtain ⟨u,rfl,rfl⟩ := t.base
  have z := poly_from π (coordinates u i)
  rw [coordinates_map,coordinates_map] at z
  exact z

def branches {A : Type*} [CommRing A] (x : Point A) : Bin A :=
  ∏ i : Fin 9, (X 0 - C (contact x (Marked.node i).1) * X 1) *
    (X 0 - C (contact x (Marked.node i).2) * X 1)

theorem branches_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (x : Point A) :
    MvPolynomial.map φ (branches x) = branches (φ ∘ x) := by
  simp [branches,contact]

theorem ChartPair.nodes (t : ChartPair π x x') : Coeff π (finite x) (finite x') := by
  obtain ⟨u,rfl,rfl⟩ := t.base
  have z := poly_from π (branches u)
  rw [branches_map,branches_map] at z
  exact z

end
end EPI.Incidence.Coble.Deform
