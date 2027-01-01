import EPI.CuspAdaptedSplit

/-! Lifting a detached family supplies independent columns in both fibers, even when the full jet map is not surjective. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

open Module EPIShared.ActualAtSitesMatrix
variable {n k d : ℕ} {ι : Type} [Fintype ι]

variable {x : ι → R K} {y : ι → R L}

def jetMap (v : Ten → K × K) (a : Div) : R K →ₗ[K] (Row (ordersOf a) → K) where
  toFun f := jetData v f a
  map_add' f g := by ext i; simp [jetData]
  map_smul' c f := by ext i; simp [jetData]

theorem jet_ideal (f : R K) :
    jetMap v a f = 0 ↔ ∀ i, f ∈ markedIdeal (v i) ^ ordersOf a i := by
  constructor
  · intro t i
    rw [marked_iff]
    intro a' b' h
    let r := EPI.PolynomialJet.index a' b'
    have u : r.degree < ordersOf a i := by unfold r;rwa [index_degree]
    obtain ⟨j,l⟩ := every_index r
    have y := congrFun t ⟨i,⟨r.degree,u⟩,j⟩
    change (shift (v i) f).coeff (EPI.PolynomialJet.index j.val j.rev.val) = 0 at y
    rwa [l] at y
  · intro h
    funext i
    exact low (h i.1) (EPI.PolynomialJet.index i.2.2.val i.2.2.rev.val)
      (by rw [index_degree,BiranII.rev_total];exact i.2.1.isLt)

theorem jet_zero (b : f ∈ ambient K a.1.toNat) :
    jetMap v a f = 0 ↔ f ∈ sections v a := by
  rw [mem_sections,jet_ideal,and_iff_right (show f.totalDegree ≤ a.1.toNat from
    by rwa [mem_restrictTotalDegree] at b)]

def jets (v : Ten → K × K) (a : Div) (x : ι → R K) : Matrix (Row (ordersOf a)) ι K :=
  Matrix.of fun i j => jetMap v a (x j) i

theorem jets_apply (v : Ten → K × K) (a : Div) (x : ι → R K) (c : ι → K) :
    (jets v a x).mulVec c = jetMap v a (∑ i, c i • x i) := by
  funext i
  simp [Matrix.mulVec,dotProduct,jets,Finset.sum_apply,mul_comm]

theorem Detached.injective (h : Detached v a x) :
    Function.Injective (jets v a x).mulVec := by
  intro b c e
  have r : (jets v a x).mulVec (b-c) = 0 := by rw [mulVec_sub,e,sub_self]
  rw [jets_apply] at r
  apply sub_eq_zero.mp
  exact funext (h.free (b-c) ((jet_zero ((ambient K a.1.toNat).sum_mem fun i _ =>
    (ambient K a.1.toNat).smul_mem _ (h.bound i))).mp r))

theorem jet_compatible (t : MarkedPair p v w) (h : Coeff p f g) (a : Div)
    (i : Row (ordersOf a)) :
    Related p (jetMap v a f i) (jetMap w a g i) := h.translated t i.1 _

omit [Fintype ι] in
theorem jets_entries (t : MarkedPair p v w) (h : ∀ i, Coeff p (x i) (y i)) (a : Div) :
    Entries p (jets v a x) (jets w a y) :=
  fun i j => jet_compatible t (h j) a i

end
end EPI.Incidence.Coble.Cusp
