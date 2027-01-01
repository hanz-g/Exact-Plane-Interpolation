import EPIPaperIActualOriginalTailAdjointSections

namespace EPI.Incidence.Coble.ActualTail.Independent
noncomputable section
set_option autoImplicit false
open Finset Module EPI.Incidence.Marked
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.MarkedSlice
open EPIOneMarkedRees EPI.Incidence.Image

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
  {f s : Bin (Geometric K)} {P : Fin 2 → Geometric K} {T : FastContacts.Family e v f}

theorem actual_residual_dimension (H : LocalModel e v f s P T)
    {Q : Div} {l S k : ℤ}
    (hd : Q.1 = 5*l+S+3*k) (hm : Q.2 0 = 3*l+k)
    (hn : ∀ i : Fin 9, 3*Q.2 i.succ = 4*l+S+3*k)
    (hl : 0 < l) (hS : 0 < S)
    (h1 : 3*|k+1| ≤ l) (h2 : -3*S ≤ k+1)
    (h3 : (k+1)^2 < 2*l*S)
    (h4 : k+1 ≤ 0 ∨ 9*(k+1)^2 ≤ 8*l*S ∨ (k+1)^2+6*S*(k+1) ≤ 2*l*S) :
    0 < norm (Q-canonical) ∧
      (∀ R : Div, Effective v R → 0 ≤ pair (Q-canonical) R) ∧
      (h0 v Q:ℤ) = 1+l*S-k*(k+1)/2 := by
  have g : (actualTailClass Q).Frame l S k := ⟨hd,hm,hn⟩
  have a : EPI.Tail.Adjoint l S (k+1) := ⟨h1,h2,h3,h4⟩
  obtain ⟨b,r,_⟩ := actual_original_tail_adjoint_sections H g hl hS a
  exact ⟨b,fun _ h => r h,actual_original_tail_adjoint_hzero H g hl hS a⟩

end
end EPI.Incidence.Coble.ActualTail.Independent
