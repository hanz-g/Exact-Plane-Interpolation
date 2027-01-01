import BiranIIBinaryForm
import BiranIIPosition

/-! One change of the actual two coordinates induces all the binary changes
    at once. The order of composition reverses under pullback. -/
namespace BiranII
noncomputable section
variable {K : Type*} [Field K] {k : ℕ}

def pointShift (a : K) : (K × K) ≃ₗ[K] (K × K) where
  toFun p := (p.1+a*p.2,p.2)
  invFun p := (p.1-a*p.2,p.2)
  left_inv p := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv p := Prod.ext (sub_add_cancel _ _) rfl
  map_add' p q := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) rfl
  map_smul' r p := Prod.ext (by simp only [RingHom.id_apply, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]; ring) rfl

def pointDilate (t : K) (ht : t ≠ 0) : (K × K) ≃ₗ[K] (K × K) where
  toFun p := (t*p.1,p.2)
  invFun p := (t⁻¹*p.1,p.2)
  left_inv _ := Prod.ext (inv_mul_cancel_left₀ ht _) rfl
  right_inv _ := Prod.ext (mul_inv_cancel_left₀ ht _) rfl
  map_add' _ _ := Prod.ext (mul_add _ _ _) rfl
  map_smul' _ _ := Prod.ext (mul_left_comm _ _ _) rfl

def represents (g : Layer K k ≃ₗ[K] Layer K k) (p : (K × K) ≃ₗ[K] (K × K)) : Prop :=
  ∀ c q, homValue (g c) q = homValue c (p q)

theorem represents_trans {g h : Layer K k ≃ₗ[K] Layer K k}
    {p q : (K × K) ≃ₗ[K] (K × K)} (e : represents g p) (f : represents h q) :
    represents (g.trans h) (q.trans p) := by
  intro c u
  exact (f _ _).trans (e _ _)

theorem represents_symm {g : Layer K k ≃ₗ[K] Layer K k} {p : (K × K) ≃ₗ[K] (K × K)}
    (e : represents g p) : represents g.symm p.symm := by
  intro c u
  have h := e (g.symm c) (p.symm u)
  rw [g.apply_symm_apply,p.apply_symm_apply] at h
  exact h.symm

def pointMotion (a b t : K) (ht : t ≠ 0) : (K × K) ≃ₗ[K] (K × K) :=
  ((pointDilate t ht).trans (pointShift a)).symm.trans
    ((LinearEquiv.prodComm K K K).trans ((pointDilate t ht).trans (pointShift b)))

theorem point_motion (k : ℕ) (a b t : K) (ht : t ≠ 0) :
    represents (binaryMotion (k+1) a b t ht) (pointMotion a b t ht) := by
  have s (z : K) : represents (shift z (k+1)) (pointShift z) :=
    fun c p => hom_shift c z p.1 p.2
  have d : represents (dilate (k+1) t ht) (pointDilate t ht) :=
    fun c p => hom_dilate c t ht p.1 p.2
  have f : represents (flipLine K (k+1)) (LinearEquiv.prodComm K K K) :=
    fun c p => hom_flip c p.1 p.2
  exact represents_trans (represents_trans (represents_trans (s b) d) f)
    (represents_symm (represents_trans (s a) d))

end
end BiranII
