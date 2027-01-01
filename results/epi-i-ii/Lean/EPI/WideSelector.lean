import EPI.WideSegments

/-! Each segment is realized by actual rows of the reduced matrix,
including constant comparisons. No uniqueness of the selector is required. -/
namespace EPI.Roster.Wide
open EPI.Sextic.Sample Polynomial EPI.Packed PaperOnePacked
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
open EPI.Roster.Five EPI.Sextic EPI.Roster.Rect

abbrev Cell := Σ t : Segment, Fin t.len

def cellsOf (ss : List Segment) : List Cell :=
  ss.flatMap fun t => List.ofFn (fun k : Fin t.len => (⟨t,k⟩ : Cell))

theorem length_cellsOf (ss : List Segment) : (cellsOf ss).length = capacity ss := by
  induction ss with
  | nil => rfl
  | cons t ts ih =>
    rw [cellsOf,List.flatMap_cons,List.length_append,List.length_ofFn,capacity,← ih]
    rfl

def tag (x : Cell) : Test :=
  let k := x.1.start + x.2.val
  match x.1.fam with
  | .opposite a s r => .opposite a s r k
  | .matching a => .matchAt a k

def value (H : ℕ) (u : ℤ) (w i j : ℕ) (x : Cell) :=
  slot (raw H u w i j x.1) (x.1.start + x.2.val)

variable {u : ℤ} {L : ℕ} {ss : List Segment} {x : Cell}

theorem on_cells (g : ss.all (valid u L) = true) (hx : x ∈ cellsOf ss) :
    valid u L x.1 = true := by
  obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp hx
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
  exact List.all_eq_true.mp g t ht

theorem has_tag (g : valid u L x.1 = true) : ∃ r : Index u L, testAt (u := u) r = tag x := by
  obtain ⟨t,j⟩ := x
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
  have h := j.isLt
  simp only [tag]
  cases e : t.fam with
  | opposite a s r =>
    rw [e] at g
    obtain ⟨i,he⟩ := List.mem_iff_get.mp (has_opposite (L := L) (U := u.toNat)
      (l := t.start+j.val) (r := r) (by simp only at g;omega) a s)
    exact ⟨.inl i,he⟩
  | matching a =>
    rw [e] at g
    cases he : t.start+j.val with
    | zero => exact ⟨.inr a,rfl⟩
    | succ k =>
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (has_match (U := u.toNat)
        (k := k) (L := L) (by simp only at g;omega) a)
      exact ⟨.inl i,hi⟩

theorem value_eq (H w i j : ℕ) (g : valid u L x.1 = true) :
    value H u w i j x ≤ 4200 ∧
      (value H u w i j x : F) = testEntry H u w i j (tag x) := by
  obtain ⟨t,k⟩ := x
  have b : t.start+t.len ≤ 227 := of_decide_eq_true (Bool.and_eq_true_iff.mp g).1
  have h := Nat.add_lt_add_left k.isLt t.start
  simp only [value,raw,tag]
  cases t.fam with
  | opposite a s r =>
    exact ⟨(jet_rep (i := i) (j := j) b r a s).bound _ h,jet_cast b r a s h⟩
  | matching a =>
    exact ⟨(match_rep (H := H) (i := i) (j := j) b u w a).bound _ h,match_cast b u w a h⟩

theorem piece_eq (H : ℕ) (u : ℤ) (w i j : ℕ) (t : Segment) :
    piece H u w i j t = word B (List.ofFn fun k : Fin t.len => value H u w i j ⟨t,k⟩) := by
  let v := raw H u w i j t / B^t.start
  have p : piece H u w i j t = v % B^t.len := by
    rw [piece,Nat.shiftRight_eq_div_pow,pow_mul,pow_mul];rfl
  rw [p,word_ofFn]
  refine (reconstruct pos _ (Nat.mod_lt v (Nat.pow_pos pos))).symm.trans ?_
  apply congrArg (encode B)
  funext k
  change slot (v % B^t.len) k.val = slot _ (t.start+k.val)
  rw [slot_trunc _ k.isLt,slot,slot,pow_add]
  unfold v
  rw [Nat.div_div_eq_div_mul]

theorem row_eq (H : ℕ) (u : ℤ) (w i j : ℕ) (ss : List Segment) :
    row H u w i j ss = word B ((cellsOf ss).map (value H u w i j)) := by
  induction ss with
  | nil => rfl
  | cons t ts ih =>
    rw [row,piece_eq,Nat.shiftLeft_eq,pow_mul,mul_comm,cellsOf,List.flatMap_cons,
      List.map_append,word_append,List.map_ofFn,List.length_ofFn,ih]
    rfl

end
end EPI.Roster.Wide
