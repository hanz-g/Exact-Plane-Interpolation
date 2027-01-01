import EPI.MarkedSliceChoice

/-! At every nearby configuration there is a unique normalized equation with residual jets in the fixed complementary columns. The entire section module can be read from its residual vector. -/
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
variable {i : CoeffCol a} {M : Complement K a d} {b : Ten → A × A}
variable {z : CoeffCol a → A} {t : Fin d → A}

theorem Panel.lift (p : Panel v a i M) (l : ∀ x, ρ (al x) = x)
    (u : ∀ x, ρ x ≠ 0 → IsUnit x) (r : reduceMarks ρ b = v) :
    Function.Bijective (block b i (M.map al)) := by
  apply linear_lift _ _ _ p.bijective u
  intro x
  have g : (M.map al).map ρ = M := by ext y j;exact l _
  rw [block_map,r,g]

def Resolved (b : Ten → A × A) (i : CoeffCol a) (N : Complement A a d)
    (c : A) (z : CoeffCol a → A) (t : Fin d → A) :=
  z i = c ∧ jetRows a b z = N *ᵥ t

variable {N : Complement A a d} {c : A} {z' : CoeffCol a → A} {t' : Fin d → A}

theorem resolved_iff (x : CoeffCol a ⊕ Fin d → A) :
    block b i N x = (fun r => r.elim c 0) ↔ Resolved b i N c (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  constructor
  · intro h
    refine ⟨congrFun h none,sub_eq_zero.mp (funext fun j => congrFun h (some j))⟩
  rintro ⟨l,m⟩
  funext r
  cases r with
  | none => exact l
  | some j => exact congrFun (sub_eq_zero.mpr m) j

theorem resolve (h : Function.Surjective (block b i N)) (c : A) :
    ∃ z t, Resolved b i N c z t := by
  obtain ⟨x,d⟩ := h (fun r => r.elim c 0)
  exact ⟨_,_,(resolved_iff x).mp d⟩

theorem Resolved.unique (h : Resolved b i N c z t) (g : Resolved b i N c z' t')
    (l : Function.Injective (block b i N)) : z = z' ∧ t = t' := by
  have k := l (((resolved_iff (Sum.elim z t)).mpr h).trans
    ((resolved_iff (Sum.elim z' t')).mpr g).symm)
  exact ⟨funext fun i => congrFun k (.inl i),funext fun j => congrFun k (.inr j)⟩

theorem Resolved.map (h : Resolved b i N c z t) (σ : A →+* B) :
    Resolved (reduceMarks σ b) i (N.map σ) (σ c) (σ ∘ z) (σ ∘ t) := by
  refine ⟨congrArg σ h.1,?_⟩
  rw [← jetRows_map,h.2,mulVec_map]

theorem Resolved.smul (h : Resolved b i N c z t) (x : A) :
    Resolved b i N (x*c) (x • z) (x • t) := by
  refine ⟨congrArg (x * ·) h.1,?_⟩
  rw [map_smul,h.2,mulVec_smul]

theorem Resolved.kernel (h : Resolved b i N c z t) (e : IsUnit c)
    (l : Function.Injective (block b i N)) (y : CoeffCol a → A) :
    jetRows a b y = 0 ↔ ∃ x : A, y = x • z ∧ x • t = 0 := by
  constructor
  · intro u
    obtain ⟨x,r⟩ := (show c ∣ y i from e.dvd)
    rw [mul_comm] at r
    have g : Resolved b i N (x*c) y 0 := ⟨r,by rw [u,mulVec_zero]⟩
    obtain ⟨w,q⟩ := (h.smul x).unique g l
    exact ⟨x,w.symm,q⟩
  rintro ⟨x,rfl,u⟩
  rw [map_smul,h.2,← mulVec_smul,u,mulVec_zero]

theorem Resolved.vanish (h : Resolved b i N c z t)
    (l : Function.Injective (block b i N)) :
    (∃ y, y i = c ∧ jetRows a b y = 0) ↔ t = 0 := by
  constructor
  · rintro ⟨y,p,g⟩
    exact (h.unique (t':=0) (z':=y) ⟨p,by rw [g,mulVec_zero]⟩ l).2
  intro u
  exact ⟨z,h.1,by rw [h.2,u,mulVec_zero]⟩

end
end EPI.Incidence.Coble.MarkedSlice
