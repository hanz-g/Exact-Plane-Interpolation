import EPI.MarkedSliceResolve

/-! The solution at nearby marks always specializes to the fixed section, with zero obstruction. Primitive lifts are detected exactly by vanishing even over rings with zero divisors. -/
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

variable {z₀ : CoeffCol a → K}

theorem Thick.twice (l : Thick ρ al) (M : Complement K a d) : (M.map al).map ρ = M := by
  ext i j
  exact l.split _

theorem Panel.residue (p : Panel v a i M) (l : Thick ρ al) (r : reduceMarks ρ b = v)
    (q : jetRows a v z₀ = 0) (h : Resolved b i (M.map al) (al (z₀ i)) z t) :
    ρ ∘ z = z₀ ∧ ρ ∘ t = 0 := by
  have k := h.map ρ
  rw [l.twice,r,l.split] at k
  exact k.unique ⟨rfl,by rw [q,mulVec_zero]⟩ p.bijective.1

theorem Panel.local_iff (p : Panel v a i M) (l : Thick ρ al) (r : reduceMarks ρ b = v)
    (q : z₀ i ≠ 0) (h : Resolved b i (M.map al) (al (z₀ i)) z t) :
    (∃ y : CoeffCol a → A, (∃ j, ρ (y j) ≠ 0) ∧ jetRows a b y = 0) ↔ t = 0 := by
  have u : IsUnit (al (z₀ i)) := l.unit _ (by rwa [l.split])
  have g := (p.lift l.split l.unit r).1
  constructor
  · rintro ⟨y,⟨j,w⟩,a⟩
    obtain ⟨x,rfl,e⟩ := (h.kernel u g y).mp a
    have k : ρ x ≠ 0 := by
      intro d
      rw [Pi.smul_apply,smul_eq_mul,map_mul,d,zero_mul] at w
      exact w rfl
    obtain ⟨x',s⟩ := (isUnit_iff_exists_inv.mp (l.unit _ k))
    rw [mul_comm] at s
    rw [← one_smul A t,← s,mul_smul,e,smul_zero]
  intro h'
  obtain ⟨y,u,e⟩ := (h.vanish g).mpr h'
  exact ⟨y,⟨i,by rwa [u,l.split]⟩,e⟩

theorem rows_zero (q : f ∈ sections v a) : jetRows a v (pack _ f) = 0 := by
  change Smoothing.tests a v (Seam.unpack (pack (a.1.toNat+1) f)) = 0
  rw [unpack_pack (.inr (Nat.lt_succ_of_le (mem_sections.mp q).1)),tests_zero q]

def Primitive (ρ : A →+* K) (a : Div) (b : Ten → A × A) : Prop :=
  ∃ y : CoeffCol a → A, (∃ j, ρ (y j) ≠ 0) ∧ jetRows a b y = 0

theorem primitive_iff :
    Primitive ρ a b ↔ ∃ f : Bin A, f.totalDegree ≤ a.1.toNat ∧
      MvPolynomial.map ρ f ≠ 0 ∧ Smoothing.tests a b f = 0 := by
  constructor
  · rintro ⟨y,⟨j,r⟩,h⟩
    refine ⟨Seam.unpack y,unpack_le _,?_,h⟩
    intro eq
    rw [unpack_map] at eq
    have k := congrArg (pack (a.1.toNat+1)) eq
    rw [pack_unpack] at k
    exact r (by simpa [pack,Function.comp_def] using congrFun k j)
  rintro ⟨f,d,r,h⟩
  have g := unpack_pack (n:=a.1.toNat+1) (P:=f) (.inr (Nat.lt_succ_of_le d))
  refine ⟨pack _ f,?_,?_⟩
  · by_contra! l
    have p : ρ ∘ pack (a.1.toNat+1) f = 0 := funext l
    apply r
    rw [← g,unpack_map,p]
    simp [Seam.unpack]
  change Smoothing.tests a b (Seam.unpack (pack (a.1.toNat+1) f)) = 0
  rw [g,h]

end
end EPI.Incidence.Coble.MarkedSlice
