import EPI.MarkedSliceNatural

/-! The ten-dimensional germ on marks is cut out by existence of a primitive slow section and constancy of one marked coordinate. Its fast locus is the base point. -/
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

def Cut (v : Ten → K × K) (H : Germ.Chart) (k : Ten × Fin 2)
    (ρ : A →+* K) (al : K →+* A) (b : Ten → A × A) :=
  Based v H ρ al b ∧ Primitive ρ slow b ∧ position b k = al (position v k)

def only (x : Fin 10 → A) : Axes A := ⟨x,0,0⟩

theorem Encodes.cut_iff (t : Encodes v f p H k S ρ al b u₀) (h : Adapted v f p H k S)
    (l : Thick ρ al) : Cut v H k ρ al b ↔ u₀ = only u₀.fast := by
  obtain ⟨r,_,_,j,w⟩ := t.info h l
  rw [Cut,j,w,add_eq_left]
  constructor
  · rintro ⟨_,a,c⟩
    cases u₀
    dsimp only [only] at *
    rw [a,c]
  exact fun a => ⟨r,congrArg Axes.slow a,congrArg Axes.along a⟩

def TenSlice (v : Ten → K × K) (H : Germ.Chart) (k : Ten × Fin 2)
    (ρ : A →+* K) (al : K →+* A) := { b // Cut v H k ρ al b }

def TenParams (ρ : A →+* K) := {x : Fin 10 → A // ρ ∘ x = 0}

theorem Adapted.ten (h : Adapted v f p H k S) (l : Thick ρ al) :
    ∃ e : TenSlice v H k ρ al ≃ TenParams ρ, ∀ b,
      Encodes v f p H k S ρ al b.val (only (e b).val) ∧
      (Primitive ρ fast b.val ↔ (e b).val = 0) := by
  have r (b : TenSlice v H k ρ al) : ∃ x : TenParams ρ,
      Encodes v f p H k S ρ al b.val (only x.val) := by
    obtain ⟨y,c⟩ := h.encode l b.property.1
    exact ⟨⟨y.fast,(c.info h l).2.1.1⟩,((c.cut_iff h l).mp b.property) ▸ c⟩
  choose g w using r
  have d : Function.Bijective g := by
    constructor
    · intro x y t
      have z := w x
      rw [t] at z
      exact Subtype.ext ((h.inverse l ((w y).info h l).2.1).unique z (w y))
    intro y
    have q : (only y.val).small ρ :=
      ⟨y.property,funext fun _ => map_zero _,map_zero _⟩
    obtain ⟨b,t⟩ := (h.inverse l q).exists
    let x : TenSlice v H k ρ al := ⟨b,(t.cut_iff h l).mpr rfl⟩
    exact ⟨x,Subtype.ext (congrArg Axes.fast ((w x).injective t h l))⟩
  exact ⟨Equiv.ofBijective g d,fun b => ⟨w b,((w b).info h l).2.2.1⟩⟩

theorem Adapted.origin (h : Adapted v f p H k S) (l : Thick ρ al) :
    Encodes v f p H k S ρ al (reduceMarks al v) (only 0) := by
  have x : Based v H ρ al (reduceMarks al v) :=
    ⟨funext fun i => Prod.ext (l.split _) (l.split _),fun _ => rfl⟩
  have q (a : Div) (z : R K) (m : z ∈ sections v a) :
      jetRows a (reduceMarks al v) (al ∘ pack (a.1.toNat+1) z) = 0 := by
    rw [← jetRows_map,rows_zero m]
    exact funext fun _ => map_zero _
  refine ⟨al ∘ coordinates v f p,rfl,x,⟨rfl,?_⟩,⟨rfl,?_⟩,?_⟩
  · rw [show (only (0 : Fin 10 → A)).fast = 0 from rfl,mulVec_zero]
    exact q _ _ h.fast_mem
  · rw [show (only (0 : Fin 10 → A)).slow = 0 from rfl,mulVec_zero]
    exact q _ _ h.slow_mem
  exact (add_zero _).symm

theorem Adapted.fast_origin (h : Adapted v f p H k S) (l : Thick ρ al)
    (r : Cut v H k ρ al b) : Primitive ρ fast b ↔ b = reduceMarks al v := by
  obtain ⟨y,c⟩ := h.encode l r.1
  rw [(c.info h l).2.2.1]
  constructor
  · intro t
    have z := (c.cut_iff h l).mp r
    rw [t] at z
    rw [z] at c
    exact (h.inverse l (c.info h l).2.1).unique c (h.origin l)
  rintro rfl
  exact congrArg Axes.fast (c.injective (h.origin l) h l)

end
end EPI.Incidence.Coble.MarkedSlice
