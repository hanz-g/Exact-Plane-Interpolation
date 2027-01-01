import EPIPaperIVeryGeneralCharts
import EPI.GeneralTen

/-! The projective minimum condition is precisely the original affine VeryGeneral
predicate in any common chart. The comparison ranges over every distinct tuple. -/
namespace EPI.I_II.Explicit.Minimum
noncomputable section
set_option autoImplicit false
open EPIShared.ActualAtSitesMatrix BiranII

abbrev Config := Fin 10 → Projectivization ℂ (Fin 3 → ℂ)

def dim (P : Config) (d : ℕ) (q : Fin 10 → ℕ) :=
  Module.finrank ℂ (homogeneousSystem (fun i => (P i).rep) q d)

/-- Injectivity and simultaneous minimum, with no independence or rank hypothesis. -/
def Minimal (P : Config) : Prop :=
  Function.Injective P ∧
    ∀ (d : ℕ) (q : Fin 10 → ℕ) (Q : Config), Function.Injective Q → dim P d q ≤ dim Q d q

def moved (P : Config) (a b : ℂ) (i : Fin 10) := move a b (P i).rep
def Fits (P : Config) (a b : ℂ) := ∀ i, moved P a b i 0 ≠ 0
def sites (P : Config) (a b : ℂ) := chart ∘ moved P a b

theorem has_chart (P : Config) : ∃ a b, Fits P a b :=
  exists_chart _ (fun i => (P i).rep_ne_zero)

theorem dim_chart {P : Config} {a b : ℂ} (h : Fits P a b) (q : Fin 10 → ℕ) (d : ℕ) :
    dim P d q = planeDim q (sites P a b) (d + 1) :=
  (rank_move a b (fun i => (P i).rep_ne_zero) q d).trans (system_rank h q d)

private theorem move_smul (a b c : ℂ) (x : Fin 3 → ℂ) :
    move a b (c • x) = c • move a b x := by
  funext j
  fin_cases j <;> simp [move]
  ring

private theorem inj_sites {P : Config} {a b : ℂ} (h : Fits P a b)
    (hi : Function.Injective P) : Function.Injective (sites P a b) := by
  intro i j e
  let y := moved P a b
  have t : ∀ k : Fin 3, y i k / y i 0 = y j k / y j 0 := by
    intro k
    fin_cases k
    · exact (div_self (h i)).trans (div_self (h j)).symm
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  have u : (y i 0 / y j 0) • y j = y i := by
    funext k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff (h j), mul_comm]
    exact ((div_eq_div_iff (h i) (h j)).mp (t k)).symm
  apply hi
  refine (Projectivization.mk_rep (P i)).symm.trans (Eq.trans ?_ (Projectivization.mk_rep (P j)))
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨y i 0 / y j 0, ?_⟩
  have eq := congrArg (move (-a) (-b)) u
  rw [move_smul] at eq
  simpa only [y, moved, back] using eq

private theorem lift_ne (p : ℂ × ℂ) : (![1,p.1,p.2] : Fin 3 → ℂ) ≠ 0 := by
  intro e
  exact one_ne_zero (α := ℂ) (congrFun e 0)

/-- The standard embedding of ordered affine points. -/
def embed (p : Fin 10 → ℂ × ℂ) : Config :=
  fun i => Projectivization.mk ℂ ![1,(p i).1,(p i).2] (lift_ne (p i))

private theorem embed_spec (p : Fin 10 → ℂ × ℂ) :
    Fits (embed p) 0 0 ∧ sites (embed p) 0 0 = p := by
  have spec (i : Fin 10) : ∃ c : ℂ, c ≠ 0 ∧
      moved (embed p) 0 0 i = ![c,c * (p i).1,c * (p i).2] := by
    obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ _ (lift_ne (p i))
    change (c : ℂ) • (![1,(p i).1,(p i).2] : Fin 3 → ℂ) = _ at hc
    refine ⟨c,c.ne_zero,?_⟩
    unfold moved embed
    rw [← hc]
    funext j
    fin_cases j <;> simp [move]
  constructor
  · intro i
    obtain ⟨c,hc,h⟩ := spec i
    rw [h]
    exact hc
  · funext i
    obtain ⟨c,hc,h⟩ := spec i
    change chart (moved (embed p) 0 0 i) = p i
    rw [h]
    simp [chart, mul_comm c, hc]

private theorem inj_embed {p : Fin 10 → ℂ × ℂ} (hp : Function.Injective p) :
    Function.Injective (embed p) := by
  intro i j he
  apply hp
  have hi := congrFun (embed_spec p).2 i
  have hj := congrFun (embed_spec p).2 j
  rw [← hi, ← hj]
  change chart (move 0 0 (embed p i).rep) = chart (move 0 0 (embed p j).rep)
  rw [he]

/-- The same equivalence holds in each usable chart, including for configurations
with points at infinity in the original coordinate system. -/
theorem minimal_iff_chart (P : Config) (a b : ℂ) (h : Fits P a b) :
    Minimal P ↔ EPI.Ten.VeryGeneral (sites P a b) := by
  constructor
  · rintro ⟨hi, hmin⟩
    refine ⟨inj_sites h hi, fun q D => le_antisymm ?_ (genericDim_le _ _ _)⟩
    cases D with
    | zero =>
      have hz := rank_add_planeDim q (sites P a b) 0
      rw [show tri 0 = 0 from rfl] at hz
      omega
    | succ d =>
      obtain ⟨p,hp,he⟩ := minimum_exists ℂ q (d+1)
      have hm := hmin d q (embed p) (inj_embed hp)
      rw [dim_chart h, dim_chart (embed_spec p).1, (embed_spec p).2, he] at hm
      exact hm
  · intro g
    constructor
    · intro i j he
      apply g.inj
      change chart (move a b (P i).rep) = chart (move a b (P j).rep)
      rw [he]
    intro d q Q _
    obtain ⟨c,e,hQ⟩ := has_chart Q
    rw [dim_chart h, dim_chart hQ, g.minimum]
    exact genericDim_le _ _ _

/-- No further condition on the original ten affine points is required. -/
theorem veryGeneral_iff_minimal (p : Fin 10 → ℂ × ℂ) :
    EPI.Ten.VeryGeneral p ↔ Minimal (embed p) := by
  rw [minimal_iff_chart (embed p) 0 0 (embed_spec p).1, (embed_spec p).2]

end
end EPI.I_II.Explicit.Minimum
