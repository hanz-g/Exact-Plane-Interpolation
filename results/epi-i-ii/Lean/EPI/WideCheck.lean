import EPI.WideBatch

/-! A packed left inverse gives independence for the full shifted system.
The smallness obligation bounds every inner product by 2³². -/
namespace EPI.Roster.Wide
open EPI.Sextic.Sample Polynomial EPI.Packed PaperOnePacked
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
open EPI.Roster.Five EPI.Sextic EPI.Roster.Rect Matrix Module LinearMap

theorem check {H L w : ℕ} {u : ℤ} {ts : List Tag} (ss : List Segment)
    (r : ℕ) (cs : List ℕ) (hr : 0 < r) (hwid : 10*r+10 ≤ 32 * capacity ss)
    (enough : capacity ss ≤ 0+r*cs.length)
    (small : ts.length * (1023*4200) < B)
    (hn : capacity ss = ts.length) (ok : ss.all (valid u L) = true)
    (pass : sequence (test (capacity ss) r (codes H u w ss ts)) r 0 cs = true) : Independent H u L w ts := by
  let rs := cellsOf ss
  have len : rs.length = capacity ss := length_cellsOf _
  have good (i : Fin rs.length) := on_cells ok (rs.get_mem i)
  choose selectR eqR using fun i => has_tag (good i)
  let f (i : Fin ts.length) (j : Fin rs.length) :=
    value H u w (ts.get i).1 (ts.get i).2 (rs.get j)
  have bd (i : Fin ts.length) (j : Fin rs.length) : f i j ≤ 4200 :=
    (value_eq _ _ _ _ (good j)).1
  have he (i : Fin ts.length) (j : Fin rs.length) :
      (f i j : F) = sub H u L w ts.get (selectR j) i := by
    change _ = testEntry H u w (ts.get i).1 (ts.get i).2 (testAt (u := u) (selectR j))
    rw [eqR]
    exact (value_eq _ _ _ _ (good j)).2
  have hw : codes H u w ss ts =
      List.ofFn fun i => encode (2^layout.width) (f i) := by
    unfold codes
    conv_lhs => arg 2; rw [← List.ofFn_get ts]
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    rw [Function.comp_apply,row_eq,← word_ofFn]
    change word B (rs.map _) = word B _
    conv_lhs => arg 2;arg 2;rw [← List.ofFn_get rs]
    rw [List.map_ofFn]
    rfl
  have cb : ∀ v, combine 10 v (codes H u w ss ts) < 2^(32*capacity ss) := by
    rw [hw,← len]
    exact combine_bound small f bd
  have hc := sequence_ok hr hwid cb cs enough pass
  rw [← len] at hc
  have g := le_rank (bound := 4200) layout small (by decide) (by decide)
    ((sub H u L w ts.get).submatrix selectR _root_.id).transpose f bd he _ hw hc
  rw [rank_transpose] at g
  have r := g.trans ((sub H u L w ts.get).rank_submatrix_le _ _)
  change Function.Injective (sub H u L w ts.get).mulVecLin
  rw [← ker_eq_bot,ker_eq_bot']
  exact fun v h => EPI.Orbit.independent ((len.trans hn).ge.trans r) v h

end
end EPI.Roster.Wide
