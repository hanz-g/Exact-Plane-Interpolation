import EPI.ValuedArcSmooth

/-! Homogenize affine representatives by the full prescribed degree in the same integral ring. Possible singularities on the line at infinity are retained. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}

def form (d : ℕ) (q : Bin A) : MvPolynomial (Fin 3) A :=
  ∑ k : Fin (d+1), ∑ i : Fin (k.val+1),
    C (pack (d+1) q ⟨k,i⟩) * X 1 ^ i.val * X 2 ^ i.rev.val * X 0 ^ (d-k.val)

theorem form_map (σ : A →+* B) (d : ℕ) (q : Bin A) :
    MvPolynomial.map σ (form d q) = form d (MvPolynomial.map σ q) := by
  simp only [form,map_sum,map_mul,map_pow,map_X,map_C,pack,coeff_map]

theorem form_degree (d : ℕ) (q : Bin A) : (form d q).IsHomogeneous d := by
  unfold form
  refine IsHomogeneous.sum _ _ _ fun k _ => IsHomogeneous.sum _ _ _ fun i _ => ?_
  have e := ((isHomogeneous_C_mul_X_pow (pack (d+1) q ⟨k,i⟩) (1 : Fin 3) i.val).mul
    (isHomogeneous_X_pow 2 i.rev.val)).mul (isHomogeneous_X_pow 0 (d-k.val))
  rwa [BiranII.rev_total,Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)] at e

theorem affine_form (l : q.totalDegree ≤ d) : affine (form d q) = q := by
  have t : q ∈ LinearMap.range (polynomial K (d+1)) := by
    rwa [polynomial_range,mem_restrictTotalDegree]
  obtain ⟨c,rfl⟩ := t
  have z : pack _ (polynomial K _ c) = packSource K _ c :=
    funext fun i => polynomial_coeff c i.1 i.2
  simp only [form,z]
  rw [polynomial_apply]
  simp [affine,MvPolynomial.algebraMap_eq,packSource]
  rfl

theorem Linked.forms (t : Linked π q q') (d : ℕ) :
    Linked π (form d q) (form d q') := by
  obtain ⟨Q,rfl,rfl⟩ := t
  exact ⟨form d Q,form_map _ _ _,form_map _ _ _⟩

theorem recover_form (h : F.IsHomogeneous d) : form d (affine F) = F :=
  affine_unique (form_degree ..) h (affine_form (affine_degree h))

end
end EPI.Incidence.Coble.ValuedArc
