import EPI.MarkedSliceMatrix

/-! The formal coordinates generate the literal determinantal ideals of the original plane jet problems, on every split nilpotent base. -/
namespace EPI.Incidence.Coble.MarkedSlice
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Germ
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {ρ : A →+* K} {al : K →+* A} {H : Germ.Chart} {k : Ten × Fin 2}
variable {W W' : Variables → A} {Z : Variables → K} {τ : Fin 4 ↪ Ten}
variable {b b' : Ten → A × A} {S : Columns K} {u₀ u₁ : Axes A}

def universalJump (a : Div) : Ideal Ground :=
  maximal (universalMatrix ℤ (ordersOf a) (a.1.toNat+1))

theorem maximal_map {κ : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix κ ι A) (σ : A →+* B) :
    (maximal D).map σ = maximal (D.map σ) := by
  rw [maximal,maximal,Ideal.map_span,← Set.range_comp]
  congr 1
  apply congrArg Set.range
  funext s
  rw [Function.comp_apply,RingHom.map_det]
  rfl

theorem jump_eq (a : Div) (b : Ten → A × A) :
    (universalJump a).map (evaluateFamily b) = jump a b := by
  rw [universalJump,maximal_map,jump,jet_actual]

theorem Encodes.ideals (r : Encodes v f p H k S ρ al b u₀)
    (h : Adapted v f p H k S) (l : Thick ρ al) :
    (universalJump fast).map (evaluateFamily b) = Ideal.span (Set.range u₀.fast) ∧
    (universalJump slow).map (evaluateFamily b) = Ideal.span (Set.range u₀.slow) := by
  obtain ⟨W,rfl,w⟩ := r
  rw [jump_eq,jump_eq]
  exact ⟨w.left.ideal (h.left.lift l.split l.unit w.based.1)
    (l.unit _ (by rw [l.split];exact h.pivots.1)),
    w.right.ideal (h.right.lift l.split l.unit w.based.1)
    (l.unit _ (by rw [l.split];exact h.pivots.2))⟩

theorem Adapted.normal_form (h : Adapted v f p H k S) (l : Thick ρ al) :
    ∃ e : Marks v H ρ al ≃ Params ρ, ∀ b,
      Encodes v f p H k S ρ al b.val (e b).val ∧
      (universalJump fast).map (evaluateFamily b.val) = Ideal.span (Set.range (e b).val.fast) ∧
      (universalJump slow).map (evaluateFamily b.val) = Ideal.span (Set.range (e b).val.slow) := by
  obtain ⟨e,r⟩ := h.chart_exists l
  exact ⟨e,fun b => ⟨r b,(r b).ideals h l⟩⟩

theorem Adapted.ten_ideals (h : Adapted v f p H k S) (l : Thick ρ al) :
    ∃ e : TenSlice v H k ρ al ≃ TenParams ρ, ∀ b,
      Encodes v f p H k S ρ al b.val (only (e b).val) ∧
      (universalJump fast).map (evaluateFamily b.val) = Ideal.span (Set.range (e b).val) ∧
      (universalJump slow).map (evaluateFamily b.val) = ⊥ := by
  obtain ⟨e,r⟩ := h.ten l
  refine ⟨e,fun b => ?_⟩
  have p := (r b).1
  obtain ⟨a,c⟩ := p.ideals h l
  refine ⟨p,a,c.trans ?_⟩
  apply le_bot_iff.mp
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact Ideal.zero_mem _

end
end EPI.Incidence.Coble.MarkedSlice
