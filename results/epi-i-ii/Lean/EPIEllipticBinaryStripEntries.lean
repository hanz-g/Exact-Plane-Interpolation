import EPIEllipticBinaryStripMultiplier

/-! An allowed slot is a free coordinate. Ineligible entries vanish. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

abbrev Grid (n : ℕ) (h : ℤ) := Fin (n+1) × Fin h.toNat

def allowed (N : ℤ) (a : Grid n h) : Prop := Even ((a.2.val:ℤ)+N-a.1.val)

abbrev Entry (n : ℕ) (h N : ℤ) := {x : Grid n h // allowed N x}

def fill (x : Entry n h N → L₀) (p : Grid n h) :=
  if e : allowed N p then x ⟨p,e⟩ else 0

def propagate (q : 0 < h) (R : L₀ˣ) (x : Entry n h N → L₀) (i : Fin (n+1)) (v : ℤ) :=
  if Even (v+N-i.val) then jump n h R v * fill x (slot q i v) else 0

theorem propagate_base (q : 0 < h) (e : 2*N = n+h) (R : L₀ˣ)
    (x : Entry n h N → L₀) : Base h N R (propagate q R x) := by
  constructor
  · exact fun _ _ b => ite_eq_right b
  intro i v
  simp only [propagate,slot_next,parity_step e,jump_next q]
  split <;> simp only [mul_assoc,mul_zero]

theorem propagate_in (q : 0 < h) (R : L₀ˣ) (x : Entry n h N → L₀)
    (p : Entry n h N) : propagate q R x p.val.1 p.val.2.val = x p := by
  have he : Even ((p.val.2.val:ℤ)+N-p.val.1.val) := p.property
  rw [propagate,ite_eq_left he,jump_in,one_mul,slot_in]
  change fill x p.val = x p
  rw [fill,dite_eq_left p.property]

end
end EPI.Elliptic.Binary
