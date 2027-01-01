import EPI.MarkedSliceLinear

/-! Border each jet matrix by a pivot row and a chosen family of obstruction columns. Both the border and the tests commute with change of rings. -/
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

abbrev CoeffCol (a : Div) := Column (a.1.toNat+1)
abbrev TestRow (a : Div) := Row (ordersOf a)
abbrev Complement (A : Type*) (a : Div) (d : ℕ) := Matrix (TestRow a) (Fin d) A

def jetRows (a : Div) (b : Ten → A × A) : (CoeffCol a → A) →ₗ[A] TestRow a → A where
  toFun x := Smoothing.tests a b (Seam.unpack x)
  map_add' x y := by
    have l : Seam.unpack (x+y) = Seam.unpack x + Seam.unpack y := by
      simp [Seam.unpack,Finset.sum_add_distrib]
    funext i
    rw [l,Smoothing.tests,map_add]
    rfl
  map_smul' c x := by
    have l : Seam.unpack (c • x) = c • Seam.unpack x := by
      simp only [Seam.unpack,Pi.smul_apply,Finset.smul_sum,smul_monomial]
    funext i
    rw [l,Smoothing.tests,smul_eq_C_mul,map_mul,atPoint_C,coeff_C_mul]
    rfl

def reduceMarks (ρ : A →+* B) (b : Ten → A × A) (i : Ten) :=
  (ρ (b i).1,ρ (b i).2)

theorem jetRows_map (ρ : A →+* B) (b : Ten → A × A) (x : CoeffCol a → A) :
    ρ ∘ jetRows a b x = jetRows a (reduceMarks ρ b) (ρ ∘ x) := by
  change ρ ∘ Smoothing.tests a b (Seam.unpack x) = _
  rw [tests_map,unpack_map]
  rfl

def block (b : Ten → A × A) (i : CoeffCol a) (M : Complement A a d) :
    (CoeffCol a ⊕ Fin d → A) →ₗ[A] Option (TestRow a) → A where
  toFun x := fun r => r.elim (x (.inl i)) (jetRows a b (x ∘ Sum.inl) - M *ᵥ (x ∘ Sum.inr))
  map_add' x y := by
    funext r
    cases r with
    | none => rfl
    | some r =>
      change (jetRows a b (x ∘ Sum.inl + y ∘ Sum.inl) -
        M *ᵥ (x ∘ Sum.inr + y ∘ Sum.inr)) r = _
      rw [map_add,mulVec_add,add_sub_add_comm]
      rfl
  map_smul' c x := by
    funext r
    cases r with
    | none => rfl
    | some r =>
      change (jetRows a b (c • (x ∘ Sum.inl)) - M *ᵥ (c • (x ∘ Sum.inr))) r = _
      rw [map_smul,mulVec_smul,← smul_sub]
      rfl

theorem mulVec_map {κ η : Type*} [Fintype η] (ρ : A →+* B)
    (M : Matrix κ η A) (u : η → A) :
    ρ ∘ M.mulVec u = (M.map ρ).mulVec (ρ ∘ u) := by
  funext i
  simp [Matrix.mulVec,dotProduct,map_sum]

theorem block_map (ρ : A →+* B) (b : Ten → A × A) (i : CoeffCol a)
    (M : Complement A a d) (x : CoeffCol a ⊕ Fin d → A) :
    ρ ∘ block b i M x = block (reduceMarks ρ b) i (M.map ρ) (ρ ∘ x) := by
  funext r
  cases r with
  | none => rfl
  | some r =>
    change ρ (jetRows a b (x ∘ Sum.inl) r - (M *ᵥ (x ∘ Sum.inr)) r) = _
    rw [map_sub,show ρ _ = _ from congrFun (jetRows_map ρ b (a:=a) (x ∘ Sum.inl)) r,
      show ρ _ = _ from congrFun (mulVec_map ρ M (x ∘ Sum.inr)) r]
    rfl

end
end EPI.Incidence.Coble.MarkedSlice
