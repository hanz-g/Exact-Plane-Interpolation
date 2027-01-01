import BiranIINativeTopJetTraceMotion
import BiranIIMulti

/-! A single exact linear block of the original matching equations:
actual atSites for each marked inner plane and actual top restriction
against the same outer restriction map. Its kernel is canonically the
existing actual multiSeam over the original jet kernels, not an
arbitrary replacement coefficient space. -/
namespace BiranII.NativeActualJetSeamConstraint
open BiranII BiranII.NativeTopJetTraceMotion LinearMap
set_option autoImplicit false
noncomputable section
universe u v w z
variable {k : Type u} [Field k] {ι : Type v} {J : ι → Type w}
variable {V : Type z} [AddCommGroup V] [Module k V]
variable (d : ι → ℕ) (n : ∀ i, J i → ℕ) (p : ∀ i, J i → k × k)
variable (r : ∀ i, V →ₗ[k] Layer k (d i))

def actualJetSeamConstraint :
    (V × (∀ i, Lower k (d i+1))) →ₗ[k]
      ((∀ i, Targets k (n i)) × (∀ i, Layer k (d i))) where
  toFun x := (fun i => atSites (n i) (p i) (d i+1) (x.2 i),
    fun i => r i x.1 - (show Layer k (d i) from x.2 i (Fin.last (d i))))
  map_add' x y := by
    apply Prod.ext
    · funext i
      exact (atSites (n i) (p i) (d i+1)).map_add (x.2 i) (y.2 i)
    · funext i
      change r i (x.1+y.1)-((show Layer k (d i) from x.2 i (Fin.last (d i)))+(show Layer k (d i) from y.2 i (Fin.last (d i)))) =
        (r i x.1-(show Layer k (d i) from x.2 i (Fin.last (d i))))+(r i y.1-(show Layer k (d i) from y.2 i (Fin.last (d i))))
      rw [map_add]
      abel
  map_smul' a x := by
    apply Prod.ext
    · funext i
      exact (atSites (n i) (p i) (d i+1)).map_smul a (x.2 i)
    · funext i
      change r i (a • x.1)-a • (show Layer k (d i) from x.2 i (Fin.last (d i))) =
        a • (r i x.1-(show Layer k (d i) from x.2 i (Fin.last (d i))))
      rw [map_smul,smul_sub]

theorem mem_actualJetSeamConstraint_ker (x : V × (∀ i, Lower k (d i+1))) :
    x ∈ LinearMap.ker (actualJetSeamConstraint (k := k) (V := V) d n p r) ↔
      (∀ i, atSites (n i) (p i) (d i+1) (x.2 i) = 0) ∧
      (∀ i, r i x.1 = (show Layer k (d i) from x.2 i (Fin.last (d i)))) := by
  rw [mem_ker]
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    refine ⟨fun i => congrFun h₁ i,?_⟩
    intro i
    exact sub_eq_zero.mp (congrFun h₂ i)
  · rintro ⟨h₁,h₂⟩
    apply Prod.ext
    · exact funext h₁
    · exact funext fun i => sub_eq_zero.mpr (h₂ i)

def actual_jet_seam_constraint_kernel_equiv :
    LinearMap.ker (actualJetSeamConstraint (k := k) (V := V) d n p r) ≃ₗ[k]
      multiSeam r (fun i => topJetTrace (n i) (p i) (d i)) where
  toFun x :=
    ⟨(x.val.1,fun i => ⟨x.val.2 i,mem_ker.mpr
      (((mem_actualJetSeamConstraint_ker d n p r x.val).mp x.property).1 i)⟩),
      (mem_multiSeam r (fun i => topJetTrace (n i) (p i) (d i)) _ _).mpr
        ((mem_actualJetSeamConstraint_ker d n p r x.val).mp x.property).2⟩
  invFun y :=
    ⟨(y.val.1,fun i => (y.val.2 i).val),
      (mem_actualJetSeamConstraint_ker d n p r _).mpr
        ⟨fun i => mem_ker.mp (y.val.2 i).property,
          (mem_multiSeam r (fun i => topJetTrace (n i) (p i) (d i)) _ _).mp y.property⟩⟩
  left_inv _x := Subtype.ext rfl
  right_inv _y := Subtype.ext (Prod.ext rfl (funext fun _i => Subtype.ext rfl))
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

end
end BiranII.NativeActualJetSeamConstraint
