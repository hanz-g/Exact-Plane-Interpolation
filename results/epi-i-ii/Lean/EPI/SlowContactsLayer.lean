import EPI.FastContactsResult

/-! The slow expansion along the same seam. A lift of the leading coefficient leaves a difference divisible by the original parameter, before any base change. -/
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

def binaryLayer (g k : Bin (PowerSeries K)) : Fin 2 → Bin (PowerSeries K) := ![g,k]

theorem two_terms (f g k : Bin (PowerSeries K)) :
    NodeLocal.assembled f (binaryLayer g k) = g*f + k*C PowerSeries.X := by
  rw [NodeLocal.assembled,eval_poly,Fin.sum_univ_two]
  simp [binaryLayer]

theorem divide_parameter (r : MvPolynomial.map PowerSeries.constantCoeff f₁ =
    MvPolynomial.map PowerSeries.constantCoeff g₁) :
    ∃ k, f₁ = g₁ + k*C PowerSeries.X := by
  have u : C PowerSeries.X ∣ f₁ - g₁ := by
    rw [C_dvd_iff_map_hom_eq_zero PowerSeries.constantCoeff PowerSeries.X
      (fun _ => PowerSeries.X_dvd_iff.symm),map_sub,r,sub_self]
  obtain ⟨k,e⟩ := u
  exact ⟨k,by rw [sub_eq_iff_eq_add.mp e,add_comm,mul_comm]⟩

structure Matches (S : Expansion K 11) (g : Bin K) (q : Bin (Geometric K))
    (T : Expansion K 1) : Prop where
  base : T.base = S.base
  leading : MvPolynomial.map PowerSeries.constantCoeff (T.layer 0) = g
  fixed : T.layer 0 = MvPolynomial.map PowerSeries.C g
  member : MvPolynomial.map (genericMap K) (NodeLocal.assembled T.base T.layer) = q

theorem along (t : Linked (standard K) (g * specialBase S) q₁) :
    ∃ L₀, Matches S g q₁ L₀ := by
  obtain ⟨P,b,c⟩ := t
  let G := MvPolynomial.map PowerSeries.C g
  have k : MvPolynomial.map PowerSeries.constantCoeff G = g := by
    rw [show G = _ from rfl,MvPolynomial.map_map,
      show PowerSeries.constantCoeff.comp PowerSeries.C = RingHom.id K from
        RingHom.ext PowerSeries.constantCoeff_C,MvPolynomial.map_id]
  obtain ⟨f,o⟩ := divide_parameter (f₁:=P) (g₁:=G*S.base) (by rw [map_mul,k];exact b)
  refine ⟨⟨S.base,binaryLayer G f⟩,rfl,k,rfl,?_⟩
  change MvPolynomial.map (genericMap K) (NodeLocal.assembled S.base (binaryLayer G f)) = q₁
  rw [two_terms,← o]
  exact c

end
end EPI.Incidence.Coble.SlowContacts
