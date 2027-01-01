import EPIPaperIActualOriginalGentlePoleProductGenerators

/-! Exact coefficients on the literal nonvanishing open of a section of a line bundle.
The frame of every positive power is the actual restricted tensor power of that section,
so native addition, scalar multiplication, pole-lowering z multiplication, and block
products have their genuine coefficient readbacks on the very same open. -/
namespace EPI.NativeConormalRatio
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
universe u
variable {X : Scheme.{u}}

def native_conormal_power_frame (M : InvertibleSheaf X) (z : Γ(M.obj,⊤)) (n : ℕ) :
    Γ((M.objTensorPow n).obj,M.obj.nonvanishingLocus z) :=
  tensorPowSection (M.obj.presheaf.map (M.obj.nonvanishingLocus z).leTop.op z) n

private theorem native_conormal_power_frame_generates
    (M : InvertibleSheaf X) (z : Γ(M.obj,⊤)) (n : ℕ) (hn : 0 < n) :
    M.obj.nonvanishingLocus z ≤
      (M.objTensorPow n).obj.nonvanishingLocus (native_conormal_power_frame M z n) := by
  change _ ≤ (TauCeti.tensorPow M.obj n).nonvanishingLocus
    (tensorPowSection (M.obj.presheaf.map (M.obj.nonvanishingLocus z).leTop.op z) n)
  rw [Scheme.Modules.nonvanishingLocus_tensorPowSection _ hn,Scheme.Modules.nonvanishingLocus_map]
  exact le_inf le_rfl le_rfl

def native_conormal_power_ratio (M : InvertibleSheaf X) (z : Γ(M.obj,⊤))
    (n : ℕ) (hn : 0 < n) (q : Γ((M.objTensorPow n).obj,⊤)) :
    Γ(X,M.obj.nonvanishingLocus z) :=
  Classical.choose (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
    (native_conormal_power_frame_generates M z n hn)
    ((M.objTensorPow n).obj.presheaf.map (M.obj.nonvanishingLocus z).leTop.op q))

theorem actual_native_conormal_power_ratio_spec
    (M : InvertibleSheaf X) (z : Γ(M.obj,⊤)) (n : ℕ) (hn : 0 < n)
    (q : Γ((M.objTensorPow n).obj,⊤)) :
    native_conormal_power_ratio M z n hn q • native_conormal_power_frame M z n =
      (M.objTensorPow n).obj.presheaf.map (M.obj.nonvanishingLocus z).leTop.op q :=
  Classical.choose_spec (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
    (native_conormal_power_frame_generates M z n hn)
    ((M.objTensorPow n).obj.presheaf.map (M.obj.nonvanishingLocus z).leTop.op q))

theorem actual_native_conormal_power_ratio_of_frame
    (M : InvertibleSheaf X) (z : Γ(M.obj,⊤)) (n : ℕ) (hn : 0 < n)
    (q : Γ((M.objTensorPow n).obj,⊤)) (a : Γ(X,M.obj.nonvanishingLocus z))
    (h : a • native_conormal_power_frame M z n =
      (M.objTensorPow n).obj.presheaf.map (M.obj.nonvanishingLocus z).leTop.op q) :
    native_conormal_power_ratio M z n hn q = a :=
  Scheme.Modules.injective_smul_of_le_nonvanishingLocus
    (native_conormal_power_frame_generates M z n hn)
    ((actual_native_conormal_power_ratio_spec M z n hn q).trans h.symm)

theorem actual_native_conormal_power_ratio_one
    (M : InvertibleSheaf X) (z : Γ(M.obj,⊤)) (n : ℕ) (hn : 0 < n) :
    native_conormal_power_ratio M z n hn (tensorPowSection z n) = 1 := by
  apply actual_native_conormal_power_ratio_of_frame
  exact (one_smul _ _).trans
    (Scheme.Modules.map_tensorPowSection (M.obj.nonvanishingLocus z).leTop z n).symm

theorem actual_native_conormal_power_ratio_scalar
    (M : InvertibleSheaf X) (z : Γ(M.obj,⊤)) (n : ℕ) (hn : 0 < n)
    (r : Γ(X,⊤)) (q : Γ((M.objTensorPow n).obj,⊤)) :
    native_conormal_power_ratio M z n hn (r • q) =
      X.presheaf.map (M.obj.nonvanishingLocus z).leTop.op r *
        native_conormal_power_ratio M z n hn q := by
  apply actual_native_conormal_power_ratio_of_frame
  exact (mul_smul _ _ _).trans
    ((congrArg (fun t : Γ((M.objTensorPow n).obj,M.obj.nonvanishingLocus z) =>
      X.presheaf.map (M.obj.nonvanishingLocus z).leTop.op r • t)
      (actual_native_conormal_power_ratio_spec M z n hn q)).trans
      (Scheme.Modules.map_smul (M.objTensorPow n).obj (M.obj.nonvanishingLocus z).leTop r q).symm)

theorem actual_native_conormal_power_ratio_prepend
    (M : InvertibleSheaf X) (z : Γ(M.obj,⊤)) (n : ℕ) (hn : 0 < n)
    (q : Γ((M.objTensorPow n).obj,⊤)) :
    native_conormal_power_ratio M z (n+1) (Nat.succ_pos n) (tmulRight M.obj q z) =
      native_conormal_power_ratio M z n hn q := by
  let U := M.obj.nonvanishingLocus z
  let zU : Γ(M.obj,U) := M.obj.presheaf.map U.leTop.op z
  let a := native_conormal_power_ratio M z n hn q
  apply actual_native_conormal_power_ratio_of_frame
  calc
    _ = tmulRight M.obj (a • native_conormal_power_frame M z n) zU :=
      (tmulRight_smul M.obj a (native_conormal_power_frame M z n) zU).symm
    _ = tmulRight M.obj ((M.objTensorPow n).obj.presheaf.map U.leTop.op q) zU :=
      congrArg (fun t : Γ((M.objTensorPow n).obj,U) => tmulRight M.obj t zU)
        (actual_native_conormal_power_ratio_spec M z n hn q)
    _ = _ := (Scheme.Modules.map_tmulRight M.obj U.leTop q z).symm

end
end EPI.NativeConormalRatio
