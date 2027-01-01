import EPI.EvenBinary

/-! The mixed powers of the two squares are exactly the even monomials
after the same binary motion in each degree. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}


open EPI.Leading EPI.Matching EPI.Polar Filter Conic
namespace SplitPencil
variable {p r k x y z t l n : K} {v : Diagram}

def window (a b c d : K × K) (m : ℕ) :=
  (pencil a b c d m).map (layerCoeff K (2*m))

theorem pencil_forms (h : General a b c d) (m : ℕ) :
    pencil a b c d m ≤ forms K (2*m) := by
  rw [← leading h]
  exact symbol_le ..

theorem in_window (h : General a b c d) (v : Layer K (2*m)) :
    v ∈ window a b c d m ↔ form K (2*m) v ∈ pencil a b c d m := by
  constructor
  · rintro ⟨f,u,rfl⟩
    rwa [form_of_coeff (pencil_forms h _ u)]
  · intro e
    exact ⟨_,e,form_coeff ..⟩

def term (p r k : K) (i : Fin (m+1)) : R K :=
  (second p r k ^ 2)^i.val * (axis p ^ 2)^(m-i.val)

theorem Squares.product (h : General a b c d) (u : Squares p r k a b c d)
    (i : Fin (m+1)) : term p r k i ∈ pencil a b c d m := by
  rw [pencil_eq_pow h]
  have e := Submodule.mul_mem_mul ((W a b c d).pow_mem_pow u.2 i.val)
    ((W a b c d).pow_mem_pow u.1 (m-i.val))
  rw [← pow_add,show i.val+(m-i.val) = m by omega] at e
  exact e

theorem eval_term (p r t z : K) (i : Fin (m+1)) :
    eval (markCoordinate (z,1)) (term p r (t^2) i) =
      homValue (basisTerm K i) (r*(z-p)+t^2,z-p) := by
  simp only [term,second,axis,map_mul,map_add,map_sub,map_pow,eval_C,eval_X,basis_value]
  change ((r*(z-p*1)+t^2*1)^2)^i.val*((z-p*1)^2)^(m-i.val) = _
  simp

theorem term_coeff [CharZero K] (p r : K) (ht : t ≠ 0) (i : Fin (m+1))
    (h : term p r (t^2) i ∈ forms K (2*m)) :
    layerCoeff K (2*m) (term p r (t^2) i) =
      t^(2*m) • binaryMotion _ p r t ht (basisTerm K i) := by
  apply sub_eq_zero.mp
  apply detects_affine
  intro z
  have e := form_eval (n:=2*m) ⟨_,h⟩ z
  rw [← univ_chart] at e
  change eval _ (term p r (t^2) i) = homValue (layerCoeff K (2*m) _) _ at e
  rw [eval_term,← hom_motion _ _ _ ht] at e
  simp only [homValue,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,Pi.smul_apply,smul_eq_mul,
    mul_assoc,← Finset.mul_sum] at e ⊢
  exact sub_eq_zero.mpr e.symm

end SplitPencil

end
end EPI.Quartet
