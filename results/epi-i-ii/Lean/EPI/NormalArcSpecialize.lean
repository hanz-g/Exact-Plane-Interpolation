import EPI.NormalArcChain

/-! An integral equation admits compatible coefficient derivatives, with no field of representatives required. Every jet vanishing in the generic fiber vanishes to first order. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

variable {d m n : ℕ} {P : K × K} {Q : L × L} {U : Vec K}

variable {A : Arc p} {x dx y dy : K} {b c : L}

variable {u : Motion K} {df dr : R K}
open EPI.Leading

theorem coefficients_base (h : Coeff p f g) :
    ∃ F : MvPolynomial (Fin 2) S, MvPolynomial.map p.generic F = g := by
  choose a _ r using h
  refine ⟨∑ i ∈ g.support, monomial i (a i),?_⟩
  simp only [map_sum,map_monomial,r]
  exact g.as_sum.symm

theorem from_base (A : Arc p) (F : MvPolynomial (Fin 2) S) :
    ∃ f df, Developed A f df (MvPolynomial.map p.generic F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [map_C]
    exact ⟨_,_,Developed.const
      (show Lead A (A.first a).fst (A.first a).snd (p.generic a) from ⟨a,rfl,rfl⟩)⟩
  | add f g h l =>
    obtain ⟨_,_,w⟩ := h
    obtain ⟨_,_,v⟩ := l
    rw [map_add]
    exact ⟨_,_,w.add v⟩
  | mul_X f i h =>
    obtain ⟨_,_,w⟩ := h
    rw [map_mul,map_X]
    exact ⟨_,_,w.mul (Developed.variable' _ _)⟩

theorem developed (A : Arc p) (h : Coeff p f g) : ∃ df, Developed A f df g := by
  obtain ⟨F,rfl⟩ := coefficients_base h
  obtain ⟨r,dr,z⟩ := from_base A F
  have e : r = f := by ext i;exact (z.expand.coeffs i).unique (h i)
  exact ⟨_,e ▸ z⟩

theorem Developed.orders (h : Developed A f df g) (t : ArcMotion A v w u) (i : Ten)
    (b : g ∈ markedIdeal (w i) ^ n) :
    derivative f df u i ∈ markedIdeal (v i) ^ n := by
  rw [marked_iff]
  intro x y l
  have z := h _ _ _ (t i) (EPI.PolynomialJet.index x y)
  rw [(marked_iff _ _ _).mp b _ _ l] at z
  exact z.vanish

theorem Developed.lift (h : Developed A f df g) (t : ArcMotion A v w u)
    (b : g ∈ sections w a) : Lift v a f u := by
  obtain ⟨k,l⟩ := mem_sections.mp b
  exact ⟨df,by rw [mem_restrictTotalDegree];exact h.expand.degree.trans k,
    fun i => h.orders t i (l i)⟩

theorem developed_lift (t : ArcMotion A v w u) (h : Coeff p f g)
    (b : g ∈ sections w a) : Lift v a f u := by
  obtain ⟨_,z⟩ := developed A h
  exact z.lift t b

end
end EPI.Incidence.Coble.Normal
