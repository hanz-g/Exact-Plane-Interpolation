import EPI.MarkedSliceBlock

/-! Choose representatives of a basis of the cokernel. The section gives the pivot and the dimension equality needed for invertibility. -/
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

def classes (v : Ten → K × K) (M : Complement K a d) : (Fin d → K) →ₗ[K] Coker v a :=
  (LinearMap.range (Normal.matrix v a).mulVecLin).mkQ.comp M.mulVecLin

theorem choose_columns (h : finrank K (Coker v a) = d) :
    ∃ M : Complement K a d, Function.Bijective (classes v M) := by
  let e := LinearEquiv.ofFinrankEq (R:=K) (Fin d → K) (Coker v a)
    (by rw [finrank_pi,Fintype.card_fin,h])
  let U := LinearMap.range (Normal.matrix v a).mulVecLin
  obtain ⟨g,hg⟩ := U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.mkQ_surjective)
  let P := g.comp e.toLinearMap
  refine ⟨LinearMap.toMatrix' P,?_⟩
  have t : classes v (a:=a) (LinearMap.toMatrix' P) = e.toLinearMap := by
    apply LinearMap.ext
    intro x
    change U.mkQ (LinearMap.toMatrix' P *ᵥ x) = e x
    rw [LinearMap.toMatrix'_mulVec]
    exact DFunLike.congr_fun hg (e x)
  rw [t]
  exact e.bijective

theorem onto_block (m : f ∈ sections v a) (h : pack _ f i ≠ 0)
    (l : Function.Surjective (classes v M)) : Function.Surjective (block v i M) := by
  intro Y
  let Q := (LinearMap.range (Normal.matrix v a).mulVecLin).mkQ
  obtain ⟨z,r⟩ := l (-(Q (Y ∘ some)))
  have b : differential v a f 0 = Q (Y ∘ some + M *ᵥ z) := by
    change Q (M *ᵥ z) = _ at r
    rw [map_zero,map_add,r,add_neg_cancel]
  obtain ⟨p,d,g,w⟩ := restore m h b (Y none)
  rw [still,← test_formula] at g
  refine ⟨Sum.elim (pack _ p) z,?_⟩
  funext j
  cases j with
  | none => exact w
  | some j =>
    change (Smoothing.tests a v (Seam.unpack (pack (a.1.toNat+1) p)) - M *ᵥ z) j = _
    rw [unpack_pack (Or.inr (Nat.lt_succ_of_le d)),g,add_sub_cancel_right]
    rfl

structure Panel (v : Ten → K × K) (a : Div) (i : CoeffCol a)
    (M : Complement K a d) : Prop where
  basis : Function.Bijective (classes v M)
  bijective : Function.Bijective (block v i M)

theorem panel_exists (m : f ∈ sections v a) (h : pack _ f i ≠ 0)
    (l : h0 v a = 1) (r : finrank K (Coker v a) = d) (b : 0 ≤ a.1) :
    ∃ M : Complement K a d, Panel v a i M := by
  obtain ⟨M,t⟩ := choose_columns r
  have k := coker_rank v a b
  rw [l,r,add_comm d] at k
  have z := onto_block m h t.2
  refine ⟨M,t,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr z,z⟩
  simp only [finrank_pi,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,
    CoeffCol,TestRow,card_column,card_row]
  exact k

end
end EPI.Incidence.Coble.MarkedSlice
