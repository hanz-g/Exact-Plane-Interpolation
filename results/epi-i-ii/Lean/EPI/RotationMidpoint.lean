import EPI.RotationBand

/-! A compact midpoint proposal evaluated entirely in Lean. Both boundaries and every permutation are checked. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
namespace ShortGrid
open Grid

/-- Sort at the midpoint using exact residues. The only properties needed
from this proposal are checked anew by the kernel. -/
def make (k a b : ℕ) : ℕ :=
  let xs := (List.range k).insertionSort fun i j =>
    ((a+b)*i)%2000000 ≤ ((a+b)*j)%2000000
  xs.foldr (fun i u => i+64*(((a+b)*i)/2000000)+4096*u) 0

def low (k p x : ℕ) : ℤ :=
  (List.range k).foldl (fun l j => min l (scaled k x j p)) 0

def ok (k a b : ℕ) (s : ℤ) :=
  let x := make k a b
  check k a b x s (low k a x) (low k b x)

theorem band {k a b : ℕ} {s : ℤ} (h : ok k a b s = true) : Band k a b s :=
  slice (x:=make k a b) (l:=low k a (make k a b)) (r:=low k b (make k a b)) h

end ShortGrid

end
end EPI.Moment.Rotation
