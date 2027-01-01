import EPI.QuartetLeading

/-! Unequal multiplicities and changes of labels used for the three selected edges. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

variable {x y z t : ℕ}

structure Marks (a b c d : K × K) (x y z t : ℕ) (f : R K) : Prop where
  one : f ∈ markedIdeal a ^ x
  two : f ∈ markedIdeal b ^ y
  three : f ∈ markedIdeal c ^ z
  four : f ∈ markedIdeal d ^ t

def weights (x y z t : ℕ) : Fin 4 → ℕ := ![x,y,z,t]

theorem marks_iff : Marks a b c d x y z t f ↔
    ∀ i, f ∈ markedIdeal (sites a b c d i) ^ weights x y z t i := by
  constructor
  · intro h i
    fin_cases i
    · exact h.one
    · exact h.two
    · exact h.three
    · exact h.four
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩

theorem weight_length (x y z t : ℕ) :
    jetLength (weights x y z t) = tri x + tri y + tri z + tri t := by
  simp [jetLength,weights,Fin.sum_univ_succ,add_assoc]

theorem rotate (h : area a b c ≠ 0) : area b c a ≠ 0 := by rwa [← cycle]
theorem reverse (h : area a b c ≠ 0) : area b a c ≠ 0 := by rwa [exchange,neg_ne_zero]

theorem General.opp (h : General a b c d) : General c d a b :=
  ⟨h.cda,h.cdb,h.abc,h.abd⟩

theorem General.ac (h : General a b c d) : General a c b d :=
  ⟨rotate (reverse h.abc),rotate (rotate h.cda),rotate h.abd,rotate (rotate (reverse h.cdb))⟩

theorem General.back (h : General a b c d) : General a b d c :=
  ⟨h.abd,h.abc,reverse h.cda,reverse h.cdb⟩

theorem General.ad (h : General a b c d) : General a d c b := h.ac.back.ac

theorem General.bc (h : General a b c d) : General b c a d := h.opp.back.opp.ac

theorem Marks.opp (h : Marks a b c d x y z t f) : Marks c d a b z t x y f :=
  ⟨h.three,h.four,h.one,h.two⟩

theorem Marks.ac (h : Marks a b c d x y z t f) : Marks a c b d x z y t f :=
  ⟨h.one,h.three,h.two,h.four⟩

theorem Marks.ad (h : Marks a b c d x y z t f) : Marks a d c b x t z y f :=
  ⟨h.one,h.four,h.three,h.two⟩

theorem Marks.bc (h : Marks a b c d x y z t f) : Marks b c a d y z x t f :=
  ⟨h.two,h.three,h.one,h.four⟩

theorem Marks.of_bc (h : Marks b c a d y z x t f) : Marks a b c d x y z t f :=
  ⟨h.three,h.one,h.two,h.four⟩

theorem Marks.fits (h : Marks a b c d m m m m f) : Fits a b c d m f :=
  ⟨h.one,h.two,h.three,h.four⟩

end
end EPI.Quartet
