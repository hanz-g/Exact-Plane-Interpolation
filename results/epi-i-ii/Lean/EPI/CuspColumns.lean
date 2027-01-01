import EPI.CuspRealized

/-! The 55 remaining coefficients are exactly the degree twelve plane forms vanishing to order eight at the distinguished node. All omitted coefficients vanish by the two bounds. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

def neighbour : Div := (12,fun i => if i=0 then 8 else 3)

theorem first_site (x : Point K) : site x 0 = (0,0) := by
  simp [site,pointOn,terms,ordered,pointTerms,Term.atPoint]

theorem unshift (f : R K) : shift (0,0) f = f := by
  have h : (shift ((0,0) : K × K)).toAlgHom = AlgHom.id K (R K) := by
    apply MvPolynomial.algHom_ext
    intro i
    change shift (0,0) (MvPolynomial.X i : R K) = MvPolynomial.X i
    simp [shift_X,show markCoordinate ((0,0) : K × K) i = 0 by fin_cases i <;> rfl]
  exact DFunLike.congr_fun h f

set_option maxRecDepth 50000
set_option maxHeartbeats 2500000

theorem col_range : ∀ i : Fin 55, 8 ≤ (col i).1 + (col i).2 ∧
    (col i).1+(col i).2 ≤ 12 := by decide +kernel

theorem col_unique : ∀ i j : Fin 55, col i = col j → i = j := by decide +kernel

theorem col_full : ∀ i j : Fin 13, 8 ≤ i.val+j.val → i.val+j.val ≤ 12 →
    ∃ t, col t = (i.val,j.val) := by decide +kernel

def exponent (j : Fin 55) := EPI.PolynomialJet.index (col j).1 (col j).2

theorem exponent_inj : Function.Injective exponent := by
  intro i j h
  exact col_unique i j (Prod.ext (index_eq.mp h).1 (index_eq.mp h).2)

theorem support_in (h : f ∈ sections (site x) neighbour) :
    f.support ⊆ univ.image exponent := by
  obtain ⟨d,t⟩ := mem_sections.mp h
  have e := t 0
  rw [first_site] at e
  change f ∈ markedIdeal (0,0) ^ 8 at e
  change f.totalDegree ≤ 12 at d
  intro i m
  have u : i.degree ≤ 12 := (le_totalDegree m).trans d
  have l : 8 ≤ i.degree := by
    by_contra! b
    have z := low e i b
    rw [unshift] at z
    exact mem_support_iff.mp m z
  rw [degree_eq] at l u
  obtain ⟨j,w⟩ := col_full ⟨i 0,by omega⟩ ⟨i 1,by omega⟩ l u
  exact mem_image.mpr ⟨j,mem_univ _,by rw [exponent,w];exact index_eta _⟩

end
end EPI.Incidence.Coble.Cusp
