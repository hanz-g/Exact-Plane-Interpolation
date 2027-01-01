import EPI.MarkedSliceAxes

/-! Each tuple of marks determines normalized representatives and exactly twelve scalars in the augmentation ideal. No equation variables remain in the domain. -/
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

structure Represents (v : Ten → K × K) (f p : R K) (H : Germ.Chart) (k : Ten × Fin 2)
    (S : Columns K) (ρ : A →+* K) (al : K →+* A) (W : Variables → A) (y : Axes A) : Prop where
  based : Based v H ρ al (marksOf W)
  left : Resolved (a:=fast) (marksOf W) H.f (S.left.map al) (al (pack 68 f H.f)) (fstEq W) y.fast
  right : Resolved (a:=slow) (marksOf W) H.slow (S.right.map al) (al (pack 7 p H.slow)) (sndEq W) y.slow
  along : W (.inl k) = al (position v k) + y.along

def Encodes (v : Ten → K × K) (f p : R K) (H : Germ.Chart) (k : Ten × Fin 2)
    (S : Columns K) (ρ : A →+* K) (al : K →+* A) (b : Ten → A × A) (y : Axes A) :=
  ∃ W, marksOf W = b ∧ Represents v f p H k S ρ al W y

theorem Adapted.encode (h : Adapted v f p H k S) (l : Thick ρ al) (r : Based v H ρ al b) :
    ∃ y, Encodes v f p H k S ρ al b y := by
  obtain ⟨x,g,w⟩ := resolve (h.left.lift l.split l.unit r.1).2 (al (pack 68 f H.f))
  obtain ⟨z,q,j⟩ := resolve (h.right.lift l.split l.unit r.1).2 (al (pack 7 p H.slow))
  exact ⟨⟨g,q,position b k - al (position v k)⟩,assembleVars b x z,rfl,r,w,j,
    (add_sub_cancel _ _).symm⟩

theorem Represents.reduce (w : Represents v f p H k S ρ al W u₀)
    (h : Adapted v f p H k S) (l : Thick ρ al) :
    ρ ∘ W = coordinates v f p ∧ u₀.small ρ := by
  obtain ⟨d,t⟩ := h.left.residue l w.based.1 (rows_zero h.fast_mem) w.left
  obtain ⟨e,r⟩ := h.right.residue l w.based.1 (rows_zero h.slow_mem) w.right
  change ρ ∘ fstEq W = pack 68 f at d
  change ρ ∘ sndEq W = pack 7 p at e
  have c : ρ ∘ W = coordinates v f p := by
    conv_lhs => rw [← assemble_of W,vars_map,w.based.1,d,e]
    rfl
  have z : ρ (W (.inl k)) = position v k := congrFun c (.inl k)
  rw [w.along,map_add,l.split,add_eq_left] at z
  exact ⟨c,t,r,z⟩

theorem Represents.functional (w : Represents v f p H k S ρ al W u₀)
    (w' : Represents v f p H k S ρ al W' u₁) (h : Adapted v f p H k S) (l : Thick ρ al)
    (r : marksOf W = marksOf W') : W = W' ∧ u₀ = u₁ := by
  have g := w.left
  have j := w.right
  rw [r] at g j
  obtain ⟨x,y⟩ := g.unique w'.left (h.left.lift l.split l.unit w'.based.1).1
  obtain ⟨p,q⟩ := j.unique w'.right (h.right.lift l.split l.unit w'.based.1).1
  have z : W = W' := by rw [← assemble_of W,r,x,p,assemble_of]
  have b := w.along
  rw [z,w'.along] at b
  have d := add_left_cancel b
  cases u₀;cases u₁
  exact ⟨z,by dsimp only at y q d;congr;exact d.symm⟩

theorem Adapted.coordinates_unique (h : Adapted v f p H k S) (l : Thick ρ al)
    (r : Based v H ρ al b) :
    ∃! y, y.small ρ ∧ Encodes v f p H k S ρ al b y := by
  obtain ⟨y,W,t,w⟩ := h.encode l r
  refine ⟨y,⟨(w.reduce h l).2,W,t,w⟩,?_⟩
  rintro z ⟨_,W',j,u⟩
  exact (u.functional w h l (j.trans t.symm)).2

end
end EPI.Incidence.Coble.MarkedSlice
