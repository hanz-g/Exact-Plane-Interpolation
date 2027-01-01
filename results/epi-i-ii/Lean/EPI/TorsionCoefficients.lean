import EPI.TorsionTwists

/-! Coefficientwise specialization as a linear and multiplicative relation on the two polynomial rings and their quotients. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

def Coeff (p : Place S K L) (f : R K) (g : R L) :=
  ∀ i, Related p (f.coeff i) (g.coeff i)

theorem Coeff.monomial' (p : Place S K L) (i : Fin 2 →₀ ℕ) {x : K} {y : L}
    (h : Related p x y) : Coeff p (monomial i x) (monomial i y) := by
  intro j
  rw [coeff_monomial,coeff_monomial]
  split
  · exact h
  exact .zero _

theorem Coeff.constant {x : K} {y : L} (h : Related p x y) : Coeff p (C x) (C y) :=
  Coeff.monomial' p 0 h

def polynomialLink (p : Place S K L) : RingLink p (R K) (R L) where
  rel := Coeff p
  zero := by intro i; rw [AddMonoidAlgebra.coeff_zero,AddMonoidAlgebra.coeff_zero]; exact .zero _
  one := Coeff.monomial' p 0 (.one p)
  add := by
    intro u v a b j k i
    rw [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_add]
    exact (j i).add (k i)
  sub := by
    intro u v a b j k i
    rw [AddMonoidAlgebra.coeff_sub,AddMonoidAlgebra.coeff_sub]
    exact (j i).sub (k i)
  smul := by
    intro a b u v j k i
    rw [AddMonoidAlgebra.coeff_smul,AddMonoidAlgebra.coeff_smul]
    exact j.mul (k i)
  mul := by
    intro u v a b j k i
    rw [coeff_mul,coeff_mul]
    exact Related.sum _ fun e _ => (j _).mul (k _)

def quotientLink (p : Place S K L) (f : R K) (g : R L) : RingLink p (Coord f) (Coord g) where
  rel := fun u v => ∃ a b, Coeff p a b ∧ res f a = u ∧ res g b = v
  zero := ⟨0,0,(polynomialLink p).zero,map_zero _,map_zero _⟩
  one := ⟨1,1,(polynomialLink p).one,map_one _,map_one _⟩
  add := by
    rintro _ _ _ _ ⟨a,b,h,rfl,rfl⟩ ⟨c,d,l,rfl,rfl⟩
    exact ⟨_,_,(polynomialLink p).add h l,map_add _ _ _,map_add _ _ _⟩
  sub := by
    rintro _ _ _ _ ⟨a,b,h,rfl,rfl⟩ ⟨c,d,l,rfl,rfl⟩
    exact ⟨_,_,(polynomialLink p).sub h l,map_sub _ _ _,map_sub _ _ _⟩
  smul := by
    rintro a b _ _ h ⟨c,d,l,rfl,rfl⟩
    exact ⟨_,_,(polynomialLink p).smul h l,map_smul _ _ _,map_smul _ _ _⟩
  mul := by
    rintro _ _ _ _ ⟨a,b,h,rfl,rfl⟩ ⟨c,d,l,rfl,rfl⟩
    exact ⟨_,_,(polynomialLink p).mul h l,map_mul _ _ _,map_mul _ _ _⟩

end
end EPI.Incidence.Coble.Torsion
