import EPIPaperIMarkedSmoothZeroModel

/-! A genuine one-column free presentation in degree zero for each height, with its entries and its differential. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential

open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.Hartogs EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.PlaneBase
open EPI.PolynomialJet
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}

attribute [local instance] Hartogs.over
variable {A : Type u} [CommRing A] {b : Ten → A × A}
variable {ρ : A →+* K} {al : K →+* A}
variable {d : ℕ} {a : Div} {i : CoeffCol a} {M : Complement K a d}

attribute [local instance] RingHom.ker_isPrime

abbrev column (g : Fin d → Base v) : Matrix (Fin d) (Fin 1) (Base v) :=
  Matrix.of fun j _ => g j

theorem column_pivot (g : Fin d → Base v) :
    Pivot ((column g).map (origin v)) 0 := by
  intro x c _
  exact funext fun j => (congrArg x (Subsingleton.elim j 0)).trans c

theorem column_ideal (g : Fin d → Base v) :
    maximal (column g) = Ideal.span (Set.range g) := by
  obtain ⟨z,c,j⟩ := residual_column (taken _ (atMarks_surj v)) (local_unit v) (column_pivot g)
  rw [j,show (column g).mulVec z = g by
    funext l
    simp [column, Matrix.mulVec, dotProduct,c]]

structure Block (v : Ten → K × K) (a : Div) (d : ℕ) : Prop where
  data : ∃ g : Fin d → Base v, ComputesZero v a (column g) ∧
    maximal (column g) = near v a ∧ near v a = Ideal.span (Set.range g) ∧
    ∀ y : Fin d → K, ∃ w : Motion K, ∀ j, move v w (g j) = eps (y j)

theorem block {x : Motion K → Fin d → K} (b : Determinantal v a)
    (h : Rows v (locus K a) x) (u : Function.Surjective x) : Block v a d := by
  obtain ⟨g,j,t⟩ := h
  have r : maximal (column g) = near v a := (column_ideal g).trans j.symm
  refine ⟨g,?_,r,j,?_⟩
  · intro S _ σ
    obtain ⟨E⟩ := b.allSections σ
    obtain ⟨F,_⟩ := kernel_coefficient σ (taken _ (atMarks_surj v)) (local_unit v) (column_pivot g)
    rw [r] at F
    exact ⟨F.trans E.symm⟩
  intro y
  obtain ⟨w,rfl⟩ := u y
  exact ⟨w,t w⟩

end
end EPI.Incidence.Coble.MarkedSmooth
