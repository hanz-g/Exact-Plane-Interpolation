import EPISchemeNativeCoverRectangularFrameTransitions

/-! One common scalar on one actual native cover pair, separately
typed before any concrete chart specialization. The rectangular
transport is precisely the existing strict mixed-intersection theorem. -/
noncomputable section
namespace EPI.SchemeNativeCoverFrameCocycle
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {M N : X.Modules}

def NativeCoverPairScalar
    {ι : Type u} {C : ι → X.Opens}
    (F : NativeCoverFrames C M) (G : NativeCoverFrames C N) (i j : ι) : Prop :=
  ∃ r : Γ(X,C i ⊓ C j),
      F.on j (C i ⊓ C j) inf_le_right = r • F.on i (C i ⊓ C j) inf_le_left ∧
      G.on j (C i ⊓ C j) inf_le_right = r • G.on i (C i ⊓ C j) inf_le_left

theorem nativeCoverPairScalar_intro
    {ι : Type u} {C : ι → X.Opens}
    (F : NativeCoverFrames C M) (G : NativeCoverFrames C N) (i j : ι)
    (r : Γ(X,C i ⊓ C j))
    (hF : F.on j (C i ⊓ C j) inf_le_right = r • F.on i (C i ⊓ C j) inf_le_left)
    (hG : G.on j (C i ⊓ C j) inf_le_right = r • G.on i (C i ⊓ C j) inf_le_left) : NativeCoverPairScalar F G i j :=
  ⟨r,hF,hG⟩

theorem sameNativeFrameTransitions_of_rectangular_pair_scalars
    {α β : Type u} {C : α × β → X.Opens}
    (F : NativeCoverFrames C M) (G : NativeCoverFrames C N)
    (mix : ∀ a b k l, C (a,k) ⊓ C (b,l) ≤ C (a,l))
    (row : ∀ a k l, NativeCoverPairScalar F G (a,k) (a,l))
    (column : ∀ a b l, NativeCoverPairScalar F G (a,l) (b,l)) : SameNativeFrameTransitions F G :=
  sameNativeFrameTransitions_of_rectangular_edges F G mix row column

end EPI.SchemeNativeCoverFrameCocycle
