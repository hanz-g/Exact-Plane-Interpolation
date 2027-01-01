import EPI.SeamNodeLocalCorrect

/-! An inverse function theorem for two polynomials with arbitrary coefficients over a split nilpotent thickening. -/
namespace EPI.Incidence.Coble.NodeLocal
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {D E D' E' : Fin 2 → A}

theorem advance_point (l : Thick ρ al)
    (t : Independent z (MvPolynomial.map ρ F) (MvPolynomial.map ρ G))
    (p : ρ ∘ x = z) (r : I ≤ RingHom.ker ρ)
    (h : a - eval x F ∈ I) (k : b - eval x G ∈ I) :
    ∃ y, ρ ∘ y = z ∧ a - eval y F ∈ RingHom.ker ρ * I ∧ b - eval y G ∈ RingHom.ker ρ * I := by
  obtain ⟨D,f⟩ := divided p p F
  obtain ⟨E,g⟩ := divided p p G
  obtain ⟨y,u,m,n⟩ := cramer (det_unit l t f g) h k
  have q : ρ ∘ (x+y) = z := by
    funext i
    rw [Function.comp_apply,Pi.add_apply,map_add,RingHom.mem_ker.mp (r (u i)),add_zero]
    exact congrFun p i
  exact ⟨_,q,residual p q u f m,residual p q u g n⟩

theorem inverse (l : Thick ρ al)
    (t : Independent z (MvPolynomial.map ρ F) (MvPolynomial.map ρ G))
    (h : ρ a = eval z (MvPolynomial.map ρ F))
    (k : ρ b = eval z (MvPolynomial.map ρ G)) :
    ∃! x, ρ ∘ x = z ∧ eval x F = a ∧ eval x G = b := by
  have w (n : ℕ) : ∃ x, ρ ∘ x = z ∧ a - eval x F ∈ RingHom.ker ρ ^ (n+1) ∧
      b - eval x G ∈ RingHom.ker ρ ^ (n+1) := by
    induction n with
    | zero =>
      have p : ρ ∘ (al ∘ z) = z := funext fun i => l.split _
      refine ⟨_,p,?_,?_⟩
      · rw [zero_add,pow_one,RingHom.mem_ker,map_sub,map_value p,h,sub_self]
      · rw [zero_add,pow_one,RingHom.mem_ker,map_sub,map_value p,k,sub_self]
    | succ n u =>
      obtain ⟨x,p,r,s⟩ := u
      rw [pow_succ' _ (n+1)]
      exact advance_point l t p (Ideal.pow_le_self (Nat.succ_ne_zero _)) r s
  obtain ⟨n,v⟩ := l.nil
  obtain ⟨x,p,r,s⟩ := w n
  rw [pow_succ,v,zero_mul] at r s
  have f := (sub_eq_zero.mp (Ideal.mem_bot.mp r)).symm
  have g := (sub_eq_zero.mp (Ideal.mem_bot.mp s)).symm
  exact ⟨x,⟨p,f,g⟩,fun _ d => coordinates_eq l t p d.1
    (d.2.1.trans f.symm) (d.2.2.trans g.symm)⟩

end
end EPI.Incidence.Coble.NodeLocal
