import EPI.MarkedSliceTarget

/-! The twelve-parameter normal form on the marks alone, including both directions of the parametrization and exact incidence tests. -/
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

theorem Adapted.inverse (h : Adapted v f p H k S) (l : Thick ρ al) (t : u₀.small ρ) :
    ∃! b, Encodes v f p H k S ρ al b u₀ := by
  obtain ⟨W,⟨q,r⟩,z⟩ := Implicit.artin_inverse l.split l.nil h.regular.2 (demand_base h l t)
  refine ⟨marksOf W,⟨W,rfl,(demand_iff q).mp r⟩,?_⟩
  rintro _ ⟨W',rfl,w⟩
  have c := (w.reduce h l).1
  exact congrArg marksOf (z W' ⟨c,(demand_iff c).mpr w⟩)

theorem Encodes.info (t : Encodes v f p H k S ρ al b u₀) (h : Adapted v f p H k S)
    (l : Thick ρ al) :
    Based v H ρ al b ∧ u₀.small ρ ∧
    (Primitive ρ fast b ↔ u₀.fast = 0) ∧ (Primitive ρ slow b ↔ u₀.slow = 0) ∧
    position b k = al (position v k) + u₀.along := by
  obtain ⟨W,rfl,w⟩ := t
  exact ⟨w.based,(w.reduce h l).2,h.left.local_iff l w.based.1 h.pivots.1 w.left,
    h.right.local_iff l w.based.1 h.pivots.2 w.right,(position_of W k).trans w.along⟩

theorem Encodes.injective (t : Encodes v f p H k S ρ al b u₀)
    (t' : Encodes v f p H k S ρ al b u₁) (h : Adapted v f p H k S) (l : Thick ρ al) :
    u₀ = u₁ :=
  (h.coordinates_unique l (t.info h l).1).unique
    ⟨(t.info h l).2.1,t⟩ ⟨(t'.info h l).2.1,t'⟩

def Marks (v : Ten → K × K) (H : Germ.Chart) (ρ : A →+* K) (al : K →+* A) :=
  {b : Ten → A × A // Based v H ρ al b}

def Params (ρ : A →+* K) := {y : Axes A // y.small ρ}

theorem Adapted.chart_exists (h : Adapted v f p H k S) (l : Thick ρ al) :
    ∃ e : Marks v H ρ al ≃ Params ρ, ∀ b, Encodes v f p H k S ρ al b.val (e b).val := by
  let u := fun b : Marks v H ρ al => (h.coordinates_unique l b.property).exists.choose
  have r : ∀ b : Marks v H ρ al, (u b).small ρ ∧ Encodes v f p H k S ρ al b.val (u b) :=
    fun b => (h.coordinates_unique l b.property).exists.choose_spec
  let g := fun b : Marks v H ρ al => (⟨u b,(r b).1⟩ : Params ρ)
  have d : Function.Bijective g := by
    constructor
    · intro x y a
      have c : u x = u y := congrArg Subtype.val a
      have s := (r x).2
      rw [c] at s
      exact Subtype.ext ((h.inverse l (r y).1).unique s (r y).2)
    intro y
    obtain ⟨b,t⟩ := (h.inverse l y.property).exists
    let x : Marks v H ρ al := ⟨b,(t.info h l).1⟩
    exact ⟨x,Subtype.ext (((r x).2).injective t h l)⟩
  exact ⟨Equiv.ofBijective g d,fun b => (r b).2⟩

end
end EPI.Incidence.Coble.MarkedSlice
