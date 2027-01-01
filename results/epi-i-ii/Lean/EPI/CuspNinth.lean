import EPI.CuspJetImage

/-! The edge vector supported at the first point is in the degree eighteen image precisely when the relaxed system admits the prescribed ninth jet. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

variable {p : K × K} {d m n : ℕ}

open EPI.Leading
variable {r : ℕ}

open EPI.Incidence.Coble.Torsion
variable {e : FieldOfDefinition →+* K}

open EPIShared.ActualAtSitesMatrix BiranII

variable {q : R K}

theorem relaxed_data (t : f ∈ sections v relaxed) :
    jetData v f partner = edge (top 9 (shift (v 0) f)) := by
  apply edge_iff.mpr
  intro i u h
  by_cases b : i = 0
  · subst i
    change u.degree < 10 at h
    rw [ite_eq_left rfl,top,coeff_homogeneousComponent]
    split
    · rfl
    exact low (first_order t) _ (by omega)
  rw [ite_eq_right b]
  exact low (other_order t b) _ (by simpa [ordersOf,partner,systemClass,b] using h)

theorem recover (d : f.totalDegree ≤ partner.1.toNat) (a : q.IsHomogeneous 9)
    (l : jetData v f partner = edge q) :
    f ∈ sections v relaxed ∧ top 9 (shift (v 0) f) = q := by
  have b := edge_iff.mp l
  constructor
  · refine mem_sections.mpr ⟨d,fun i => (marked_iff _ _ _).mpr ?_⟩
    intro x y h
    have e := b i (EPI.PolynomialJet.index x y)
    rw [index_degree] at e
    by_cases t : i = 0
    · subst i
      change x+y < 9 at h
      have c := e (show x+y < 10 by omega)
      rw [ite_eq_left rfl,← homogeneousComponent_eq_self a,coeff_homogeneousComponent,
        index_degree,ite_eq_right h.ne] at c
      exact c
    simpa [t] using e (by simpa [ordersOf,partner,relaxed,systemClass,t] using h)
  · ext u
    rw [top,← homogeneousComponent_eq_self a,coeff_homogeneousComponent,
      coeff_homogeneousComponent]
    split
    · simpa using b 0 u (show u.degree < 10 by omega)
    rfl

theorem edge_image (a : q.IsHomogeneous 9) :
    edge q ∈ LinearMap.range (jetMatrix v (ordersOf partner) 19).mulVecLin ↔
      ∃ P ∈ sections v relaxed, top 9 (shift (v 0) P) = q := by
  rw [show 19 = partner.1.toNat+1 by rfl,in_image_iff]
  constructor
  · rintro ⟨P,d,l⟩
    exact ⟨P,recover d a l⟩
  · rintro ⟨P,t,rfl⟩
    exact ⟨P,(mem_sections.mp t).1,relaxed_data t⟩

end
end EPI.Incidence.Coble.Cusp
