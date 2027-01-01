import EPI.EvenChoice

/-! The same coordinate motion used for binary transversality acts on
the pair of squares by an explicitly controlled scalar. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}


open EPI.Leading EPI.Matching EPI.Polar Filter Conic
namespace SplitPencil
variable {p r k x y z t l n : K} {v : Diagram}

theorem hom_motion {j : ℕ} (c : Layer K j) (p r : K) (ht : t ≠ 0) (z : K) :
    t^j * homValue (binaryMotion (j+1) p r t ht c) (z,1) =
      homValue c (r*(z-p)+t^2,z-p) := by
  let A := (shift p (j+1)).trans (dilate (j+1) t ht)
  let B := ((shift r (j+1)).trans (dilate (j+1) t ht)).trans (flipLine K (j+1))
  let d := binaryMotion (j+1) p r t ht c
  have h : A d = B c := A.apply_symm_apply (B c)
  have u := congrArg (fun y : Layer K j => homValue y (z-p,t)) h
  simp only [A,B,LinearEquiv.trans_apply,hom_dilate,hom_shift,hom_flip] at u
  have e : (t*(z-p)+p*t,t) = t • (z,(1:K)) := by
    ext <;> simp
    ring
  rw [e,hom_smul,show t*t+r*(z-p) = r*(z-p)+t^2 from by ring] at u
  exact u

def slot (i : Fin (m+1)) : Fin (2*m+1) := ⟨2*i.val,by omega⟩

def basisTerm (K : Type*) [Field K] (i : Fin (m+1)) : Layer K (2*m) :=
  Pi.basisFun K _ (slot i)

theorem basis_value (i : Fin (m+1)) (x y : K) :
    homValue (basisTerm K i) (x,y) = (x^2)^i.val*(y^2)^(m-i.val) := by
  rw [homValue,Finset.sum_eq_single (slot i)]
  · have z : (slot i).rev.val = 2*(m-i.val) := by
      have h := rev_total (slot i)
      change 2*i.val + _ = _ at h
      omega
    rw [z,basisTerm,Pi.basisFun_apply,Pi.single_eq_same,one_mul,← pow_mul,← pow_mul]
    rfl
  · intro j _ h
    simp [basisTerm,h]
  · simp

def evenTerms (K : Type*) [Field K] (m : ℕ) :=
  Submodule.span K (Set.range (basisTerm K (m:=m)))

theorem terms_rank (K : Type*) [Field K] (m : ℕ) :
    finrank K (evenTerms K m) = m+1 := by
  have h : Function.Injective (slot (m:=m)) := by
    intro i j a
    have z : 2*i.val = 2*j.val := congrArg Fin.val a
    exact Fin.ext (by omega)
  have e : LinearIndependent K (basisTerm K (m:=m)) :=
    (Pi.basisFun K (Fin (2*m+1))).linearIndependent.comp slot h
  rw [evenTerms,finrank_span_eq_card e,Fintype.card_fin]

end SplitPencil

end
end EPI.Quartet
