import EPI.SlowContactsDirections

/-! Obtain the pencil over the original power-series place. The normalized slow equation differs by a nonzero scalar from the member already proved smooth. -/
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

theorem pencil_same (l : Equation (point e) F) (r : Aligned (point e) (direction u (affine F)))
    (k : Center (point e) (affine F) u W G₀)
    (p : Solution (base (point e) (affine F) u W G₀) y)
    [CharZero K] [IsAlgClosed K] :
    let Y := generic (genericMap K) y
    ∃ g c, ValuedArc.Pencil (standard K) e F Y.sites (marks (genericMap K) y) Y.sextic g c := by
  intro Y
  have b := p.lifted k (generic_inj K)
  have z := Rigidity.rigid e l r k (generic_inj K) p
  have t : At (standard K) u Y.velocity := fun i => (p.specializes k.bound (generic_inj K)).velocity i
  exact ValuedArc.pencil e l r t b.special b.sextic b.marked z.1.marks
    (unchanged _ _) b.first (Function.update_self ..) b.parameter (step_ne (generic_inj K))

theorem same_equation (h : h0 v slow = 1) (t : Actual v slow s)
    (k : q₁ ∈ sections v slow) (n : q₁ ≠ 0) :
    ∃ c : Geometric K, c ≠ 0 ∧ c • s = q₁ := by
  rw [h0_eq t.effective.1] at h
  have u : Submodule.span (Geometric K) {s} = sections v slow := by
    apply Submodule.eq_of_le_of_finrank_le (by rw [Submodule.span_singleton_le_iff_mem];exact t.mem)
    rw [h,finrank_span_singleton t.nz]
  rw [← u,Submodule.mem_span_singleton] at k
  obtain ⟨c,rfl⟩ := k
  exact ⟨c,fun e => n (by rw [e,zero_smul]),rfl⟩

end
end EPI.Incidence.Coble.SlowContacts
