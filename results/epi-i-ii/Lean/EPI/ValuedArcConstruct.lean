import EPI.ValuedArcPencil

/-! Choose a lift of the cubic through the nine unchanged marks. The resulting slow equation specializes to the original sextic, with a nonzero smoothing coefficient. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {old moved : Ten → L × L} {s' : R L}

theorem pencil [CharZero K] [IsAlgClosed K] [IsAlgClosed L] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (u : Aligned (point e) (direction z (affine F)))
    (r : At π z Z) (m : Coeff π (affine F) j') (d : j' ∈ sections old J)
    (a : MarkedPair π (site (point e)) old) (a' : MarkedPair π (site (point e)) moved)
    (w : SameNine old moved) (g : old 0 = (0,0)) (t : moved 0 = move h Z)
    (b : Related π 0 h) (k : h ≠ 0) :
    ∃ q' c, Pencil π e F old moved j' q' c := by
  obtain ⟨q,q',p,_,p',_,lq⟩ := a'.equations nine_primitive
  have q₀ := away_square p
  have sq := (of_coeff lq).mul (of_coeff lq)
  have q₁ : away old (q'*q') := (sq.val (mark_coord a 0)).ne q₀
  have j₂ : j' ∈ markedIdeal (0,0) ^ 2 := by
    rw [← g]
    exact (mem_sections.mp d).2 0
  have m0 := avoids l u r m j₂ b k
  obtain ⟨c,y,n⟩ := slow_form w d (m.ne (affine_sextic e l).1.nz) p' q₁
  have s := mem_one.mp (show j' + c • (q'*q') ∈ markedIdeal (moved 0) ^ 1 from
    (mem_sections.mp y).2 0)
  have z := parameter_small (of_coeff m) sq (mark_coord a' 0)
    (mem_two.mp ((mem_sections.mp (sextic_sections e l)).2 0)).1 q₀ s
  refine ⟨q',c,l,a,a',w,d,of_coeff m,p',⟨_,sq,q₀⟩,z,?_,y,n⟩
  intro p
  rw [p,zero_smul,add_zero,t] at s
  exact m0 s

theorem Pencil.projection [CharZero K] (t : Pencil π e F old moved j' q' c)
    (l : Normalizes π) (k : P' ≠ 0)
    (p : Singular P' (form 6 (j' + c • (q'*q')))) :
    ∃ (i : Ten) (z : L × L), At π (markCoordinate (site (point e) i)) (markCoordinate z) ∧
      Singular (markCoordinate z) (j' + c • (q'*q')) ∧ P' 0 ≠ 0 ∧ P' = P' 0 • planePoint z := by
  have m := t.limit.forms 6
  rw [recover_form t.equation.degree] at m
  have h := specialize_mark e t.equation m (form_degree ..) l k p
  rwa [affine_form (show (j' + c • (q'*q')).totalDegree ≤ 6 from (mem_sections.mp t.member).1)] at h

end
end EPI.Incidence.Coble.ValuedArc
