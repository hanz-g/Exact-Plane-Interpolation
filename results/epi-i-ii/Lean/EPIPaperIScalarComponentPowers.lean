import EPIPaperIScalarComponentClass

/-! Allow all signed multiplicities in transition formulas at both nodes. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u

open EPI.Incidence.Coble.Copies (SpecOf)
open Branch Lift
variable {K : Type u} [Field K]
    {X Y Z : Scheme.{u}} {M N F G : X.Modules} {U V : X.Opens}
    {q : Y ⟶ X} {p : SpecOf K ⟶ Y}
    {i : (pullback q).obj M ≅ (pullback q).obj N}
    {f : LineFrame M U} {g : LineFrame N U} {r : K}
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {D : TwoEnds K X Y Z} {a b a' b' : Bool → K}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_tensorProduct)
variable {H J : LineBundleClass X}


theorem TwoEnds.Transport.div (t : D.Transport H a b) (u : D.Transport J a' b') :
    D.Transport (H/J) (a/a') (b/b') := by
  simpa only [div_eq_mul_inv] using t.mul u.inv

theorem TwoEnds.Transport.pow (t : D.Transport H a b) (n : ℕ) :
    D.Transport (H^n) (a^n) (b^n) := by
  induction n with
  | zero => simpa only [pow_zero] using TwoEnds.Transport.one D
  | succ n ih => simpa only [pow_succ] using ih.mul t

theorem TwoEnds.Transport.zpow (t : D.Transport H a b) (n : ℤ) :
    D.Transport (H^n) (a^n) (b^n) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using t.pow n
  | negSucc n => simpa only [zpow_negSucc] using (t.pow (n+1)).inv

theorem TwoEnds.Transport.prod {ι : Type*} (s : Finset ι)
    {C : ι → LineBundleClass X} {l r : ι → Bool → K}
    (h : ∀ i ∈ s, D.Transport (C i) (l i) (r i)) :
    D.Transport (∏ i ∈ s, C i) (∏ i ∈ s, l i) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using TwoEnds.Transport.one D
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
