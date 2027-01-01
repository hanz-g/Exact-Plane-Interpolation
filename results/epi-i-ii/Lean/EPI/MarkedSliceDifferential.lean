import EPI.MarkedSliceDual

/-! Along the ten-dimensional germ the slow obstruction vanishes and the fast obstruction identifies its tangent with the full fast cokernel. -/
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
variable {b : Ten → D K × D K} {i : CoeffCol a} {M : Complement K a d}
variable {z : CoeffCol a → D K} {t : Fin d → D K}
variable {S : Columns K} {y₀ : Axes (D K)}

theorem Encodes.speeds (r : Encodes v f p H k S (red K) (liftK K) b y₀)
    (h : Adapted v f p H k S) :
    differential v fast f (velocity b) = classes v S.left (fun j => (y₀.fast j).snd) ∧
    differential v slow p (velocity b) = classes v S.right (fun j => (y₀.slow j).snd) ∧
    velocity b k.1 k.2 = y₀.along.snd := by
  obtain ⟨W,rfl,w⟩ := r
  refine ⟨h.left.first h.fast_mem w.based.1 w.left,h.right.first h.slow_mem w.based.1 w.right,?_⟩
  change (position (marksOf W) k).snd = _
  rw [position_of,w.along,TrivSqZeroExt.snd_add]
  exact zero_add _

def infinitesimal (x : Fin 10 → K) := only (eps ∘ x)

theorem factor_first {z : Fin 10 → D K} (l : red K ∘ z = 0) :
    z = eps ∘ (fun j => (z j).snd) := funext fun j => TrivSqZeroExt.ext (congrFun l j) rfl

theorem Adapted.tangent (h : Adapted v f p H k S) (y : Coker v fast) :
    ∃! b, Cut v H k (red K) (liftK K) b ∧ differential v fast f (velocity b) = y := by
  obtain ⟨x,rfl⟩ := h.left.basis.2 y
  have t : (infinitesimal x).small (red K) := ⟨rfl,rfl,rfl⟩
  obtain ⟨b,c⟩ := (h.inverse (dual_thick K) t).exists
  refine ⟨b,⟨(c.cut_iff h (dual_thick K)).mpr rfl,(c.speeds h).1⟩,?_⟩
  rintro b' ⟨g,l⟩
  obtain ⟨z,q⟩ := h.encode (dual_thick K) g.1
  rw [(q.speeds h).1] at l
  have d := h.left.basis.1 l
  have u := factor_first (q.info h (dual_thick K)).2.1.1
  rw [d] at u
  have w := (q.cut_iff h (dual_thick K)).mp g
  rw [u] at w
  rw [w] at q
  exact (h.inverse (dual_thick K) t).unique q c

theorem Adapted.slow_zero (h : Adapted v f p H k S)
    (g : Cut v H k (red K) (liftK K) b) :
    differential v slow p (velocity b) = 0 ∧ velocity b k.1 k.2 = 0 := by
  obtain ⟨y,c⟩ := h.encode (dual_thick K) g.1
  rw [(c.cut_iff h (dual_thick K)).mp g] at c
  obtain ⟨_,l,t⟩ := c.speeds h
  exact ⟨l.trans (map_zero _),t⟩

end
end EPI.Incidence.Coble.MarkedSlice
