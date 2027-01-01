import EPI.MarkedSliceResidue

/-! On any four-mark slice, choose ten fast and one slow obstruction columns. The twelfth parameter is the displacement of a single free marked coordinate. -/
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
variable {b b' : Ten → A × A}

structure Columns (K : Type*) where
  left : Complement K fast 10
  right : Complement K slow 1

structure Adapted (v : Ten → K × K) (f p : R K) (H : Germ.Chart) (k : Ten × Fin 2)
    (S : Columns K) : Prop where
  fast_mem : f ∈ sections v fast
  slow_mem : p ∈ sections v slow
  pivots : Good H f p
  regular : Regular H (coordinates v f p) k
  left : Panel v fast H.f S.left
  right : Panel v slow H.slow S.right

variable {S : Columns K}

theorem adapted (b : Disk π x v' f' p' τ H k) :
    ∃ S : Columns L, Adapted v' f' p' H k S := by
  have l := b.marked.rigid
  obtain ⟨A,h⟩ := panel_exists b.marked.fast_mem b.normalized.1
    l.2.1 l.2.2.2.1 (by decide)
  obtain ⟨B,t⟩ := panel_exists b.marked.slow_actual.mem b.normalized.2
    l.2.2.1 l.2.2.2.2 (by decide)
  exact ⟨⟨A,B⟩,b.marked.fast_mem,b.marked.slow_actual.mem,b.normalized,b.parameter,h,t⟩

structure Axes (A : Type*) where
  fast : Fin 10 → A
  slow : Fin 1 → A
  along : A

def Axes.map (y : Axes A) (σ : A →+* B) : Axes B :=
  ⟨σ ∘ y.fast,σ ∘ y.slow,σ y.along⟩

def Axes.small (y : Axes A) (ρ : A →+* K) : Prop :=
  ρ ∘ y.fast = 0 ∧ ρ ∘ y.slow = 0 ∧ ρ y.along = 0

def Based (v : Ten → K × K) (H : Germ.Chart) (ρ : A →+* K) (al : K →+* A)
    (b : Ten → A × A) :=
  reduceMarks ρ b = v ∧ ∀ j, b (H.four j) = reduceMarks al v (H.four j)

def position (b : Ten → A × A) (k : Ten × Fin 2) := markCoordinate (b k.1) k.2

def assembleVars (b : Ten → A × A) (g : FCol → A) (p : SCol → A) : Variables → A :=
  Sum.elim (position b) (Sum.elim g p)

def fstEq (W : Variables → A) (i : FCol) := W (.inr (.inl i))
def sndEq (W : Variables → A) (i : SCol) := W (.inr (.inr i))

omit [CommRing A] in
theorem position_of (W : Variables → A) (k : Ten × Fin 2) :
    position (marksOf W) k = W (.inl k) := by
  rcases k with ⟨i,j⟩
  fin_cases j <;> rfl

omit [CommRing A] in
theorem assemble_of (W : Variables → A) : assembleVars (marksOf W) (fstEq W) (sndEq W) = W := by
  funext i
  rcases i with i|i|i
  · exact position_of W i
  · rfl
  rfl

theorem position_map (σ : A →+* B) (b : Ten → A × A) (k : Ten × Fin 2) :
    position (reduceMarks σ b) k = σ (position b k) := by
  rcases k with ⟨i,j⟩
  fin_cases j <;> rfl

theorem vars_map (σ : A →+* B) (b : Ten → A × A) (g : FCol → A) (p : SCol → A) :
    σ ∘ assembleVars b g p = assembleVars (reduceMarks σ b) (σ ∘ g) (σ ∘ p) := by
  funext i
  rcases i with i|i|i
  · exact (position_map σ b i).symm
  · rfl
  rfl

end
end EPI.Incidence.Coble.MarkedSlice
