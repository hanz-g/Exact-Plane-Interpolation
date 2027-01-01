import BiranIIColumnValue
import BiranIIOpen
import BiranIIBinary

/-! Polynomial dependence of moving traces on all four entries. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K ι : Type*} [Field K] {k : ℕ}

theorem reg_minus {x y : (ι → K × K) → K} (hx : scalarRegular x) (hy : scalarRegular y) :
    scalarRegular (fun p => x p - y p) := by
  obtain ⟨P,hP⟩ := hx
  obtain ⟨Q,hQ⟩ := hy
  exact ⟨P-Q,fun p => by rw [map_sub,hP,hQ]⟩

theorem regular_columns (c : Layer K k) (i j : ι) (l : Fin (k+1)) :
    scalarRegular (fun p : ι → K × K => binaryColumns (p i) (p j) k c l) := by
  change scalarRegular (fun p : ι → K × K => homValue (hasseLayer (p i) k l.val c) (p j))
  exact reg_sum (f := fun u p => hasseLayer (p i) k l.val c u *
    (p j).1^u.val * (p j).2^u.rev.val) (fun u => reg_mul
      (reg_mul (regular_layer i c _ u) (reg_pow (reg_fst j) _)) (reg_pow (reg_snd j) _))

variable {V : Type*} [AddCommGroup V] [Module K V]
  {B : ι → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
  {d : ι → ℕ} (r : ∀ i, V →ₗ[K] Layer K (d i)) (s : ∀ i, B i →ₗ[K] Layer K (d i))

def columnTrace (p : ι × Bool → K × K) (i : ι) : B i →ₗ[K] Layer K (d i) :=
  (binaryColumns (p (i,false)) (p (i,true)) (d i)).comp (s i)

def columnMatch (p : ι × Bool → K × K) :
    (V × (∀ i, B i)) →ₗ[K] (∀ i, Layer K (d i)) :=
  (LinearMap.pi r).coprod (-(piMap (columnTrace s p)))

theorem regular_match [Fintype ι] (x : V × (∀ i, B i)) :
    vectorRegular (fun p => columnMatch r s p x) := by
  apply reg_pi
  intro i
  apply reg_pi
  intro j
  apply reg_vector
  change scalarRegular (fun p => r i x.1 j + -(columnTrace s p i (x.2 i) j))
  simp only [← sub_eq_add_neg]
  exact reg_minus (reg_const (r i x.1 j)) (regular_columns (s i (x.2 i)) (i,false) (i,true) j)

end
end BiranII
