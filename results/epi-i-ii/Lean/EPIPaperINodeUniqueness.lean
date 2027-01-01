import EPIPaperINodeCoverage

/-! Two chart choices for one geometric point agree in the overlap relation. -/
namespace EPI.Incidence.Coble.SpecialNode
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image Bridge EPI.Leading
variable {K : Type*} [Field K] {m : ℕ} {z : Fin 2 → K} {S : Expansion K m}

open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.FastCurve
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    (V : Cover T s)

variable [CharZero K]
    {p q : Window K} {R : Fin 3 → K} {u : Fin 2 → K}

theorem At.same (a : At e R u p) (b : At e R u q) (n : R ≠ 0) : SamePoint p q := by
  obtain ⟨ap,ar,ad⟩ := a
  obtain ⟨bp,br,bd⟩ := b
  have eq := ar.symm.trans n br
  cases p <;> cases q <;> simp only [SamePoint,centre,direction] at ad bd eq ⊢
  · exact eq
  · exact ap.2 (centre_mark eq)
  · exact ap.2 (centre_mark eq)
  · exact bp.2 (centre_mark eq.symm)
  · exact ⟨Option.some.inj (by rw [← ordered_index,← ordered_index,centre_eq eq]),ad.overlap bd⟩
  · exact index_ne _ (centre_eq eq)
  · exact bp.2 (centre_mark eq.symm)
  · exact index_ne _ (centre_eq eq.symm)
  exact ad.overlap bd

theorem covered (e : FieldOfDefinition →+* K) (R : Fin 3 → K) (u : Fin 2 → K)
    (m : R ≠ 0) (n : u ≠ 0) :
    ∃ p, At e R u p ∧ ∀ q, At e R u q → SamePoint p q := by
  obtain ⟨p,a⟩ := covers e R u n
  exact ⟨p,a,fun _ b => a.same b m⟩

end
end EPI.Incidence.Coble.SpecialNode
