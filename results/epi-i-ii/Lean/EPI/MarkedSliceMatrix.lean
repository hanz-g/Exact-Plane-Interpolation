import EPI.MarkedSliceExtract

/-! Recover the literal packed matrix defined by the universal marked map. Equality over the integers descends to arbitrary coefficient rings. -/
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

theorem jet_field (v : Ten → K × K) (a : Div) :
    LinearMap.toMatrix' (jetRows a v) = Normal.matrix v a := by
  have q (x : CoeffCol a → K) : jetRows a v x = Normal.matrix v a *ᵥ x := by
    obtain ⟨c,rfl⟩ := (packSource K _).surjective x
    have z : pack _ (polynomial K _ c) = packSource K _ c :=
      funext fun i => polynomial_coeff c i.1 i.2
    change Smoothing.tests a v (Seam.unpack (packSource K _ c)) =
      jetMatrix v (ordersOf a) _ *ᵥ packSource K _ c
    rw [jet_matrix_data,← z,unpack_pack (.inr (Nat.lt_succ_of_le (polynomial_degree c))),
      test_formula]
    rfl
  ext i j
  rw [LinearMap.toMatrix'_apply,q,mulVec_single_one]
  rfl

theorem jet_map (σ : A →+* B) (b : Ten → A × A) (a : Div) :
    (LinearMap.toMatrix' (jetRows a b)).map σ =
      LinearMap.toMatrix' (jetRows a (reduceMarks σ b)) := by
  ext i j
  rw [Matrix.map_apply,LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply]
  have u := jetRows_map σ b (a:=a) (Pi.single j 1)
  rw [Rigidity.single_map] at u
  exact congrFun u i

abbrev Ground := MvPolynomial (Ten × Bool) ℤ
def allMarks (i : Ten) : Ground × Ground := (X (i,true),X (i,false))

theorem eval_marks (b : Ten → A × A) : reduceMarks (evaluateFamily b) allMarks = b := by
  funext i
  simp [reduceMarks,allMarks,evaluateFamily]

theorem jet_universal (a : Div) :
    LinearMap.toMatrix' (jetRows a allMarks) = universalMatrix ℤ (ordersOf a) (a.1.toNat+1) := by
  let σ := algebraMap Ground (FractionRing Ground)
  have q := jet_map σ allMarks a
  rw [jet_field,Normal.matrix,jetMatrix,show reduceMarks σ allMarks = fiber σ allMarks from rfl,
    specialize_fiber] at q
  have u : evaluateFamily allMarks = RingHom.id Ground := by
    ext i
    · simp [evaluateFamily]
    rcases i with ⟨i,b⟩
    cases b <;>simp [allMarks,evaluateFamily]
  rw [u,RingHom.comp_id] at q
  ext i j : 1
  exact IsFractionRing.injective Ground (FractionRing Ground) (congrFun (congrFun q i) j)

theorem jet_actual (a : Div) (b : Ten → A × A) :
    LinearMap.toMatrix' (jetRows a b) =
      (universalMatrix ℤ (ordersOf a) (a.1.toNat+1)).map (evaluateFamily b) := by
  rw [← jet_universal,jet_map,eval_marks]

end
end EPI.Incidence.Coble.MarkedSlice
