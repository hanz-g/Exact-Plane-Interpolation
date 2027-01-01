import EPI.NestedMinor

/-! One certificate per sequence of shifted columns. Test indices
and column labels may be packed. Their arithmetic content is checked
against the actual row formulas by the kernel. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
open EPI.Packed EPI.Hasse PaperOnePacked

def words (H : ℕ) (u : ℤ) (L z B : ℕ) (rs : List ℕ) (ts : List Tag) :=
  ts.map fun a => packed H u z B (chosen u L rs) a.1 a.2

def goodColumns (H : ℕ) (ts : List Tag) := ts.all (fun a => decide (a.1 ≤ H))

theorem check {H L z : ℕ} {u : ℤ} {ts : List Tag} (cfg : Layout) (rs : List ℕ)
    (hl : cfg.limit < 2^cfg.width) (hh : 1021*cfg.limit+1 < 2^cfg.width)
    (small : ts.length * ((2^cfg.scalar-1)*1020) < 2^cfg.width)
    (hn : rs.length = ts.length) (good : goodColumns H ts = true)
    (hc : Covered (audit cfg 1021 rs.length (words H u L z (2^cfg.width) rs ts))
      0 rs.length) : Independent H u L z ts := by
  let f (i : Fin ts.length) (j : Fin rs.length) :=
    cell H u z (ts.get i).1 (ts.get i).2 (testAt (u := u) (select u L (rs.get j)))
  have he (i : Fin ts.length) (j : Fin rs.length) :
      (f i j : F) = sub H u L z ts.get (select u L (rs.get j)) i := by
    have e : (ts.get i).1 ≤ H := of_decide_eq_true (List.all_eq_true.mp good _ (List.get_mem _ i))
    exact cell_cast _ _ _ _ _ e _
  have hw : words H u L z (2^cfg.width) rs ts =
      List.ofFn fun i => encode (2^cfg.width) (f i) := by
    unfold words
    conv_lhs => arg 2; rw [← List.ofFn_get ts]
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => packed_eq _ _ _ _ _ _ _ _)
  have g := le_rank cfg small hl hh ((sub H u L z ts.get).submatrix
    (select u L ∘ rs.get) _root_.id).transpose f (fun _ _ => cell_small ..) he _ hw hc
  rw [rank_transpose] at g
  have r := g.trans ((sub H u L z ts.get).rank_submatrix_le _ _)
  change Function.Injective (sub H u L z ts.get).mulVecLin
  rw [← ker_eq_bot,ker_eq_bot']
  exact fun v h => Orbit.independent (hn.ge.trans r) v h

def cells (n b x : ℕ) := (List.range n).map (fun i => (x >>> (b*i)) % 2^b)

def labels (n x : ℕ) : List Tag := (cells n 20 x).map (fun t => (t%1024,t/1024))

end
end EPI.Roster.Five
