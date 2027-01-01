import EPI.UpperMatch

/-! A rank-nullity inequality for restriction to the graph. We only
require the zero-trace system to inject into the residual problem. -/
namespace EPI.Roster.Upper
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Matrix Module LinearMap

variable {K : Type*} [Field K] {H P U L : ℕ}
variable {A B D : Contact → K}

theorem via_image {V W Z : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module K V] [Module K W] [Module K Z] [FiniteDimensional K W]
    (f : V →ₗ[K] Z) (g : W →ₗ[K] Z) (hf : Function.Injective f)
    (h : ∀ x, ∃ y, f x = g y) : finrank K V ≤ finrank K W := by
  have a : LinearMap.range f ≤ LinearMap.range g := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,e⟩ := h x
    exact ⟨y,e.symm⟩
  rw [← finrank_range_of_inj hf]
  exact (Submodule.finrank_mono a).trans g.finrank_range_le

def restriction (A B D : Contact → K) (H P U L : ℕ) :
    Space A B D H P U L →ₗ[K] K[X] where
  toFun f := Rect.graph f.val 0
  map_add' f g := by
    simp only [graph_zero,Submodule.coe_add]
    rw [show encode (f.val+g.val) = encode f.val + encode g.val from
      map_add (encodeLinear K _ _) _ _,eval_add]
  map_smul' c f := by
    simp only [graph_zero,Submodule.coe_smul,RingHom.id_apply]
    rw [show encode (c • f.val) = c • encode f.val from
      map_smul (encodeLinear K _ _) _ _,eval_smul]

def residualMap (A B D : Contact → K) (H P U L : ℕ) :
    Space A (next A B D) D H P (U-2) L →ₗ[K] Plane K :=
  (LinearMap.mulLeft K (Direct.L K)).comp
    ((encodeLinear K H P).comp (Space _ _ _ _ _ _ _).subtype)

set_option maxHeartbeats 600000 in
theorem residue [Infinite K] (reg : Regular A) (B D : Contact → K) (H P U L : ℕ) :
    finrank K (ker (restriction A B D (H+2) (P+1) U (L+1))) ≤
      finrank K (Space A (next A B D) D H P (U-2) L) := by
  let s := Space A B D (H+2) (P+1) U (L+1)
  let k := ker (restriction A B D (H+2) (P+1) U (L+1))
  let f := (encodeLinear K (H+2) (P+1)).comp (s.subtype.comp k.subtype)
  refine via_image (K:=K) (V:=↥k) (W:=↥(Space A (next A B D) D H P (U-2) L))
    (Z:=Plane K) f (residualMap A B D H P U L) ?_ ?_
  · exact (show Function.Injective (encodeLinear K (H+2) (P+1)) from encode_injective).comp
      (s.subtype_injective.comp k.subtype_injective)
  intro v
  obtain ⟨w,e⟩ := split v.val.val (mem_ker.mp v.property)
  have m := (member reg _).mp v.val.property
  exact ⟨⟨w,(member reg _).mpr ⟨shift _ _ e m.1,shift_matched _ _ e m.2⟩⟩,e⟩

theorem step [Infinite K] (reg : Regular A) (B D : Contact → K) (H P U L : ℕ) :
    finrank K (Space A B D (H+2) (P+1) U (L+1)) ≤
      finrank K (LinearMap.range (restriction A B D (H+2) (P+1) U (L+1))) +
      finrank K (Space A (next A B D) D H P (U-2) L) := by
  rw [← (restriction A B D (H+2) (P+1) U (L+1)).finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left (residue reg B D H P U L) _

end
end EPI.Roster.Upper
