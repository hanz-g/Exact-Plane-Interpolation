import EPI.SlowContactsRate

/-! After translation the leading tangent of the normalized slow equation is exactly h times a regular linear form with the prescribed two nonzero endpoint values. -/
namespace EPI.Incidence.Coble.SlowContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

variable {S : Expansion K 11} {L₀ : Expansion K 1}
variable {g₁ f₁ : Bin (PowerSeries K)} {q₁ : Bin (Geometric K)}
variable {T : FastContacts.Family e v q}

open FastCurve
variable {s : Bin (Geometric K)} {b₀ b₁ : Bool} {i' : Fin 2}

variable {old moved : Ten → L × L} {j' q' s' : Bin L} {c h : L} {Z : Fin 2 → L}

theorem leading_line (p : ValuedArc.Pencil π e F old moved j' q' c)
    (r : At π u Z) (m : moved 0 = move h Z) (o : old 0 = (0,0))
    (l : Related π 0 h) (n : h ≠ 0) :
    ∃ g : Bin L, Coeff π (top 1 (direction u (affine F))) g ∧
      top 1 (shift (moved 0) (j' + c • (q'*q'))) = h • g := by
  obtain ⟨q,d,_⟩ := p.perturbation
  have a : j' ∈ markedIdeal (0,0) ^ 2 := by
    rw [← o]
    exact (mem_sections.mp p.double).2 0
  have k := lower_zero a (by decide : 1 < 2)
  rw [unshift] at k
  have b := second_order p r m o l n
  have z := (displacement_link l r p.linked).add ((of_coeff (Coeff.constant b)).mul
    (of_coeff (Coeff.translated d.coefficient p.after 0)))
  rw [map_zero,zero_mul,add_zero,← MvPolynomial.smul_eq_C_mul] at z
  refine ⟨_,Coeff.top_pair z.coefficient 1,?_⟩
  rw [map_add,map_smul,m,displaced,map_add,← MvPolynomial.smul_eq_C_mul,
    map_smul,map_add,map_add,map_smul,map_smul,k,zero_add,smul_add,smul_smul,mul_div_cancel₀ _ n]

theorem unit_direction [CharZero K] (e : FieldOfDefinition →+* K)
    (a : Aligned (point e) f) (t : Represents (endVector (point e) b₀) i z) :
    eval (ray i (z 1)) (top 1 f) ≠ 0 := by
  have d : eval (endVector (point e) b₀) (top 1 f) ≠ 0 := by
    cases b₀
    · exact a.balanced.normalized
    change atEnd (point e) (top 1 f) ≠ 0
    rw [a.finish]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨_,k,_,h⟩ := t
  have y : (top 1 f).IsHomogeneous 1 := homogeneousComponent_isHomogeneous _ _
  rw [h,y.eval_smul] at d
  exact right_ne_zero_of_mul d

end
end EPI.Incidence.Coble.SlowContacts
