import EPI.ConicDrift

/-! Identify the leading output with the successive pure-power jets
on the original insertion space, up to explicit nonzero constants. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

variable {x y z : K}

variable {s : K} {j : ℕ}

variable {v : Diagram}

variable {o : Cluster K} {e : ℕ}

open LinearMap EPI.Collision
namespace Model
variable (w : Model o s)

variable [CharZero K]

omit [CharZero K] in
theorem obound (o : Cluster K) (h : 4 ≤ o.v.core.h) :
    count o ≤ o.v.core.h-4+1 := by
  have l := o.v.core.half
  unfold count
  omega

def output (h : 4 ≤ o.v.core.h) (s : K) (i : Fin (count o)) : o.Insert :=
  jet (powerBasis K (o.v.core.h-4)) s (i.castLE (obound o h))

omit [CharZero K] in
theorem limit_eq (i : Fin (count o)) :
    w.seed.limit (count o) i.val =
      Star.cubic s w.x w.y w.z * (axis s^(o.v.core.h-4-i.val)*X 1^i.val) := by
  rw [Seed.limit,w.X_eq,w.Y_eq,w.deg,w.phi_eq]

theorem output_eq (h : 4 ≤ o.v.core.h) (i : Fin (count o)) :
    o.phi*(output h s i).val =
      (scalarAt o.v s o.a o.b o.c o.d * (weight K (i.castLE (obound o h)) : K)) •
      w.seed.limit (count o) i.val := by
  rw [output,power_jet,Cluster.phi,w.orig.phi,monomialAt,Fin.rev_rev,
    w.limit_eq,smul_eq_C_mul,smul_eq_C_mul,map_mul]
  rw [show (i.castLE (obound o h)).rev.val = o.v.core.h-4-i.val by simp [Fin.rev],
    Fin.val_castLE]
  ring

def take (o : Cluster K) : R K →ₗ[K] Row o.jets o.label.val :=
  - ((residue o (o.v.l-1)).comp (LinearMap.mulLeft K o.fixed))

theorem coefficient (h : 4 ≤ o.v.core.h) (i : Fin (count o)) {g : R K}
    (hg : g = ((w.seed.unit 0)⁻¹)^(count o-i.val) • w.seed.limit (count o) i.val) :
    ∃ u : Kˣ, take o g = u • o.row (output h s i) := by
  let l := scalarAt o.v s o.a o.b o.c o.d * (weight K (i.castLE (obound o h)) : K)
  have nz : l ≠ 0 := mul_ne_zero w.orig.scalar_ne (Units.ne_zero _)
  let a := ((w.seed.unit 0)⁻¹)^(count o-i.val)
  have na : a ≠ 0 := pow_ne_zero _ (inv_ne_zero w.seed.nonzero)
  have b : l • take o (w.seed.limit (count o) i.val) = -o.row (output h s i) := by
    rw [← map_smul,show l • w.seed.limit (count o) i.val =
      o.phi*(output h s i).val from (w.output_eq h i).symm]
    change -residue o (o.v.l-1) (o.fixed*(o.phi*(output h s i).val)) =
      -residue o (o.v.l-1) (o.fixed*o.phi*(output h s i).val)
    rw [mul_assoc]
  refine ⟨Units.mk0 (-a/l) (div_ne_zero (neg_ne_zero.mpr na) nz),?_⟩
  rw [hg,map_smul]
  change a • take o _ = (-a/l) • o.row _
  rw [show o.row (output h s i) = -(l • take o (w.seed.limit (count o) i.val)) by
    rw [b,neg_neg],smul_neg,smul_smul,div_mul_cancel₀ _ nz,neg_smul,neg_neg]

end Model

end
end EPI.Quartet.Conic
