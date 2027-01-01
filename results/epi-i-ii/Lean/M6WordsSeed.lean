import M6F17KernelRow
import Mathlib.Data.Nat.Choose.Basic
namespace PaperI.M6F17
def powers : Array Nat := #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,4,8,16,15,13,9,1,2,4,8,16,15,13,9,1,2,4,8,1,3,9,10,13,5,15,11,16,14,8,7,4,12,2,6,1,3,9,10,1,4,16,13,1,4,16,13,1,4,16,13,1,4,16,13,1,4,16,13,1,5,8,6,13,14,2,10,16,12,9,11,4,3,15,7,1,5,8,6,1,6,2,12,4,7,8,14,16,11,15,5,13,10,9,3,1,6,2,12,1,7,15,3,4,11,9,12,16,10,2,14,13,6,8,5,1,7,15,3,1,8,13,2,16,9,4,15,1,8,13,2,16,9,4,15,1,8,13,2,1,9,13,15,16,8,4,2,1,9,13,15,16,8,4,2,1,9,13,15,1,10,15,14,4,6,9,5,16,7,2,3,13,11,8,12,1,10,15,14,1,11,2,5,4,10,8,3,16,6,15,12,13,7,9,14,1,11,2,5,1,12,8,11,13,3,2,7,16,5,9,6,4,14,15,10,1,12,8,11,1,13,16,4,1,13,16,4,1,13,16,4,1,13,16,4,1,13,16,4,1,14,9,7,13,12,15,6,16,3,8,10,4,5,2,11,1,14,9,7,1,15,4,9,16,2,13,8,1,15,4,9,16,2,13,8,1,15,4,9,1,16,1,16,1,16,1,16,1,16,1,16,1,16,1,16,1,16,1,16]
def pascal : Array Nat := #[1,0,0,0,0,0,1,1,0,0,0,0,1,2,1,0,0,0,1,3,3,1,0,0,1,4,6,4,1,0,1,5,10,10,5,1,1,6,15,20,15,6,1,7,21,35,35,21,1,8,28,56,70,56,1,9,36,84,126,126,1,10,45,120,210,252,1,11,55,165,330,462,1,12,66,220,495,792,1,13,78,286,715,1287,1,14,91,364,1001,2002,1,15,105,455,1365,3003,1,16,120,560,1820,4368,1,17,136,680,2380,6188,1,18,153,816,3060,8568,1,19,171,969,3876,11628]
def Ys : Array Nat := #[17,2,91,46,3,12,120,56,198,8]
def pairs (m : Nat) : List (Nat × Nat) := (List.range m).flatMap
  (fun s => (List.range (s+1)).map (fun a => (a, s-a)))
def smallCoeff (x a k : Nat) : Nat :=
  (powers.getD (20*(x%17)+(a-k)) 0 * pascal.getD (6*a+k) 0) % 17
def actualPackedRow (r : Nat) : Nat :=
  let xy := r/21
  let kl := (pairs 6).getD (r%21) (0,0)
  ((pairs 20).map (fun c => (smallCoeff xy c.1 kl.1 *
      smallCoeff (Ys.getD xy 0) c.2 kl.2) % 17)).foldr (fun a tail => a+65536*tail) 0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem actualStoredRow209 : actualPackedRow 209 = hasseRows.getD 209 0 := by rfl
set_option maxRecDepth 10000 in
private theorem powerTable : (List.range 340).all (fun i =>
    powers.getD i 0 == (i/20)^(i%20) %17)=true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pascalTable : (List.range 120).all (fun i =>
    pascal.getD i 0 == (i/6).choose (i%6))=true := by rfl
theorem powers_correct {x a : Nat} (hx : x<17) (ha : a<20) :
    powers.getD (20*x+a) 0 = x^a %17 := by
  have h := (List.all_eq_true (l := List.range 340) (p := fun i => powers.getD i 0 == (i/20)^(i%20)%17)).mp powerTable (20*x+a) (List.mem_range.mpr (by omega))
  have q : (20*x+a)/20=x := by omega
  have r : (20*x+a)%20=a := by omega
  simpa only [q,r,beq_iff_eq] using h
theorem pascal_correct {a k : Nat} (ha : a<20) (hk : k<6) :
    pascal.getD (6*a+k) 0 = a.choose k := by
  have h := (List.all_eq_true (l := List.range 120) (p := fun i => pascal.getD i 0 == (i/6).choose (i%6))).mp pascalTable (6*a+k) (List.mem_range.mpr (by omega))
  have q : (6*a+k)/6=a := by omega
  have r : (6*a+k)%6=k := by omega
  simpa only [q,r,beq_iff_eq] using h
theorem smallCoeff_correct (x a k : Nat) (ha : a<20) (hk : k<6) :
    smallCoeff x a k = (x^(a-k)*a.choose k)%17 := by
  unfold smallCoeff
  rw [powers_correct (Nat.mod_lt _ (by decide)) (by omega),pascal_correct ha hk,
    ← Nat.pow_mod, Nat.mod_mul_mod]
end PaperI.M6F17
