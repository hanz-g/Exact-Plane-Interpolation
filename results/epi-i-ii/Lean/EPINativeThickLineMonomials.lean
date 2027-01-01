import EPINativeSymmetricLineSheafMul
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Basic
import TauCeti.Algebra.Category.ModuleCat.Presheaf.SymmetricPower.Basic

/-! The actual monomial arrows of the chosen two native line inclusions.
All tensor powers are the official right-nested powers, and the
arrows use actual native symmetric-power multiplication. Their
affine readback is the literal homogeneous monomial, not an
assumed chart frame. -/
namespace EPI.NativeThickLineMonomials
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.NativeSymmetricLineSheaf
open TauCeti
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

-- The zero-degree analogue of the already verified degree-one native
-- comparison. The inverse unit is the actual sheafification map.
private theorem zeroUnitRead
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}} (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (PresheafOfModulesOfCommRing.symmetricPowerZeroIso R.obj).inv.app M.val ≫
        SheafOfModules.symmetricPowerUnit 0 M =
      ((SheafOfModules.symmetricPowerZeroIso R).inv.app M).val := by
  let O : SheafOfModules.{u} (ringCatSheaf R) := SheafOfModules.unit (ringCatSheaf R)
  let a := (SheafOfModules.symmetricPowerZeroIso R).app M
  let p := (PresheafOfModulesOfCommRing.symmetricPowerZeroIso R.obj).app M.val
  let P : PresheafOfModules.{u} (ringCatSheaf R).obj :=
    (PresheafOfModulesOfCommRing.symmetricPower 0).obj M.val
  let F := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
  let G := SheafOfModules.forget (ringCatSheaf R)
  let η : P ⟶ G.obj (F.obj P) :=
    (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app P
  let e := SheafOfModules.symmetricPowerIso 0 M
  let c : G.obj (F.obj P) ⟶ G.obj ((SheafOfModules.symmetricPower R 0).obj M) :=
    G.map e.inv
  let d : G.obj ((SheafOfModules.symmetricPower R 0).obj M) ⟶ G.obj O :=
    G.map a.hom
  have hc : e.inv ≫ a.hom = F.map p.hom ≫ (TauCeti.SheafOfModules.sheafificationIso _ O).hom := by
    erw [show a.hom = _ from SheafOfModules.symmetricPowerZeroIso_hom_app M,
      Iso.inv_hom_id_assoc]
  have h : SheafOfModules.symmetricPowerUnit 0 M ≫ a.hom.val = p.hom := by
    change (η ≫ c) ≫ d = p.hom
    have htri : η ≫ G.map
        (F.map p.hom ≫ (TauCeti.SheafOfModules.sheafificationIso _ O).hom) =
        (show P ⟶ G.obj O from p.hom) :=
      TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
        (R := ringCatSheaf R) (P := P) (M := O) p.hom
    exact (Category.assoc η c d).trans
      ((congrArg (fun k ↦ η ≫ k) (G.map_comp e.inv a.hom).symm).trans
        ((congrArg (fun k ↦ η ≫ G.map k) hc).trans htri))
  let b := G.mapIso a
  change p.inv ≫ SheafOfModules.symmetricPowerUnit 0 M = b.inv
  apply (cancel_mono b.hom).mp
  change (p.inv ≫ SheafOfModules.symmetricPowerUnit 0 M) ≫ a.hom.val = b.inv ≫ b.hom
  rw [Category.assoc, h]
  have hp : p.inv ≫ p.hom = 𝟙 (G.obj O) := p.inv_hom_id
  have hb : b.inv ≫ b.hom = 𝟙 (G.obj O) := b.inv_hom_id
  exact hp.trans hb.symm

variable {X : Scheme.{u}}

/-- Actual affine degree-zero coefficient map, preserving the same
native unit section. -/
theorem actual_native_symmetric_zero_affine
    (V : X.Modules) [V.IsQuasicoherent] {W : X.Opens} (hW : IsAffineOpen W)
    (r : Γ(X, W)) :
    (show (𝟙_ X.Modules) ⟶ symPow V 0 from
      (SheafOfModules.symmetricPowerZeroIso X.sheaf).inv.app V).app W r =
      (V.symmetricPowerSectionsIso hW 0).hom
        ((ModuleCat.symmetricPower.iso₀ ((sectionsFunctor W).obj V)).inv r) := by
  have h := congrArg (fun f ↦ f.app (op W)) (zeroUnitRead (R := X.sheaf) V)
  have hv := ConcreteCategory.congr_hom h r
  erw [PresheafOfModules.comp_app, ModuleCat.comp_apply,
    PresheafOfModulesOfCommRing.symmetricPowerZeroIso_inv_app_app] at hv
  exact hv.symm

/-- The standard homogeneous readback of the actual affine module
sections, in the unchanged sectionwise symmetric algebra. -/
def nativeHomogeneousRead (V : X.Modules) [V.IsQuasicoherent]
    {W : X.Opens} (hW : IsAffineOpen W) (n : ℕ) (s : Γ(symPow V n, W)) :
    SymmetricAlgebra Γ(X, W) ((sectionsFunctor W).obj V) :=
  ((V.symmetricPowerSectionsIso hW n).inv s).val

private theorem read_zero (V : X.Modules) [V.IsQuasicoherent]
    {W : X.Opens} (hW : IsAffineOpen W) (r : Γ(X, W)) :
    nativeHomogeneousRead V hW 0
      ((show (𝟙_ X.Modules) ⟶ symPow V 0 from
        (SheafOfModules.symmetricPowerZeroIso X.sheaf).inv.app V).app W r) =
      algebraMap Γ(X, W) (SymmetricAlgebra Γ(X, W) ((sectionsFunctor W).obj V)) r := by
  rw [actual_native_symmetric_zero_affine V hW r]
  let e := (V.symmetricPowerSectionsIso hW 0).toLinearEquiv
  let x : ((sectionsFunctor W).obj V).symmetricPower 0 :=
    (ModuleCat.symmetricPower.iso₀ ((sectionsFunctor W).obj V)).inv r
  change (e.symm (e x)).val = _
  have hx : e.symm (e x) = x := e.symm_apply_apply x
  exact (congrArg (fun y : ((sectionsFunctor W).obj V).symmetricPower 0 ↦ y.val) hx).trans
    (ModuleCat.symmetricPower.coe_iso₀_inv_apply ((sectionsFunctor W).obj V) r)

private theorem read_one (V : X.Modules) [V.IsQuasicoherent]
    {W : X.Opens} (hW : IsAffineOpen W) (t : Γ(V, W)) :
    nativeHomogeneousRead V hW 1
      ((show V ⟶ symPow V 1 from
        (SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app V).app W t) =
      SymmetricAlgebra.ι Γ(X, W) ((sectionsFunctor W).obj V) t := by
  rw [actual_native_symmetric_one_affine V hW t]
  let e := (V.symmetricPowerSectionsIso hW 1).toLinearEquiv
  let x : ((sectionsFunctor W).obj V).symmetricPower 1 :=
    (ModuleCat.symmetricPower.iso₁ ((sectionsFunctor W).obj V)).inv t
  change (e.symm (e x)).val = _
  have hx : e.symm (e x) = x := e.symm_apply_apply x
  exact (congrArg (fun y : ((sectionsFunctor W).obj V).symmetricPower 1 ↦ y.val) hx).trans
    (ModuleCat.symmetricPower.coe_iso₁_inv_apply ((sectionsFunctor W).obj V) t)

private theorem read_mul (V : X.Modules) [V.IsQuasicoherent]
    {W : X.Opens} (hW : IsAffineOpen W) (a b : ℕ)
    (s : Γ(symPow V a, W)) (t : Γ(symPow V b, W)) :
    nativeHomogeneousRead V hW (a + b)
      ((show symPow V a ⊗ symPow V b ⟶ symPow V (a+b) from
        SheafOfModules.symmetricPowerMul V a b).app W
        (tmulRight (symPow V a) t s)) =
      nativeHomogeneousRead V hW a s * nativeHomogeneousRead V hW b t := by
  let e₁ := (V.symmetricPowerSectionsIso hW a).toLinearEquiv
  let e₂ := (V.symmetricPowerSectionsIso hW b).toLinearEquiv
  let e₃ := (V.symmetricPowerSectionsIso hW (a+b)).toLinearEquiv
  obtain ⟨x, rfl⟩ := e₁.surjective s
  obtain ⟨y, rfl⟩ := e₂.surjective t
  let u : Γ(symPow V a, W) := e₁ x
  let v : Γ(symPow V b, W) := e₂ y
  let z : ((sectionsFunctor W).obj V).symmetricPower (a+b) :=
    ModuleCat.symmetricPower.mul ((sectionsFunctor W).obj V) a b (x ⊗ₜ y)
  let m : symPow V a ⊗ symPow V b ⟶ symPow V (a+b) :=
    SheafOfModules.symmetricPowerMul V a b
  have h : m.app W (tmulRight (symPow V a) (L := symPow V b) (U := W) v u) =
      (show Γ(symPow V (a+b), W) from e₃ z) :=
    actual_native_symmetric_sheaf_mul_affine V hW a b x y
  have hu : nativeHomogeneousRead V hW a u = x.val := by
    change (e₁.symm (e₁ x)).val = x.val
    exact congrArg (fun w : ((sectionsFunctor W).obj V).symmetricPower a ↦ w.val)
      (e₁.symm_apply_apply x)
  have hv : nativeHomogeneousRead V hW b v = y.val := by
    change (e₂.symm (e₂ y)).val = y.val
    exact congrArg (fun w : ((sectionsFunctor W).obj V).symmetricPower b ↦ w.val)
      (e₂.symm_apply_apply y)
  have hz : nativeHomogeneousRead V hW (a+b)
      (show Γ(symPow V (a+b), W) from e₃ z) = z.val := by
    change (e₃.symm (e₃ z)).val = z.val
    exact congrArg (fun w : ((sectionsFunctor W).obj V).symmetricPower (a+b) ↦ w.val)
      (e₃.symm_apply_apply z)
  have hread : nativeHomogeneousRead V hW (a+b)
      (m.app W (tmulRight (symPow V a) (L := symPow V b) (U := W) v u)) =
      nativeHomogeneousRead V hW (a+b)
        (show Γ(symPow V (a+b), W) from e₃ z) :=
    congrArg (fun w : Γ(symPow V (a+b), W) ↦ nativeHomogeneousRead V hW (a+b) w) h
  have hp : (z.val : SymmetricAlgebra Γ(X,W) ((sectionsFunctor W).obj V)) =
      (x.val : SymmetricAlgebra Γ(X,W) ((sectionsFunctor W).obj V)) *
      (y.val : SymmetricAlgebra Γ(X,W) ((sectionsFunctor W).obj V)) :=
    ModuleCat.symmetricPower.coe_mul_tmul ((sectionsFunctor W).obj V) x y
  have hprod : (x.val : SymmetricAlgebra Γ(X,W) ((sectionsFunctor W).obj V)) *
      (y.val : SymmetricAlgebra Γ(X,W) ((sectionsFunctor W).obj V)) =
      nativeHomogeneousRead V hW a u * nativeHomogeneousRead V hW b v :=
    congrArg₂ (fun r s : SymmetricAlgebra Γ(X,W) ((sectionsFunctor W).obj V) ↦ r * s)
      hu.symm hv.symm
  exact hread.trans (hz.trans (hp.trans hprod))

private theorem read_degree_transport (V : X.Modules) [V.IsQuasicoherent]
    {W : X.Opens} (hW : IsAffineOpen W) {a b : ℕ} (h : a = b)
    (s : Γ(symPow V a, W)) :
    nativeHomogeneousRead V hW b
      ((eqToHom (congrArg (symPow V) h)).app W s) =
      nativeHomogeneousRead V hW a s := by
  subst b
  rfl

/-- The honest map from the tensor power of the supplied line into
the actual symmetric power of the upper bundle. -/
def nativeLinePowerMap {L V : X.Modules} (i : L ⟶ V) :
    (n : ℕ) → tensorPow L n ⟶ symPow V n
  | 0 => (SheafOfModules.symmetricPowerZeroIso X.sheaf).inv.app V
  | n+1 =>
    ((i ≫ (SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app V) ▷ tensorPow L n) ≫
      (symPow V 1 ◁ nativeLinePowerMap i n) ≫
      SheafOfModules.symmetricPowerMul V 1 n ≫
      eqToHom (congrArg (symPow V) (Nat.add_comm 1 n))

/-- On each actual affine, the actual tensor-power section maps to
the literal power of the image of its original degree-one section. -/
theorem actual_native_line_power_map_readback
    {L V : X.Modules} [V.IsQuasicoherent] (i : L ⟶ V)
    {W : X.Opens} (hW : IsAffineOpen W) (e : Γ(L, W)) (n : ℕ) :
    nativeHomogeneousRead V hW n ((nativeLinePowerMap i n).app W
        (tensorPowSection e n)) =
      SymmetricAlgebra.ι Γ(X, W) ((sectionsFunctor W).obj V) (i.app W e) ^ n := by
  induction n with
  | zero =>
    change nativeHomogeneousRead V hW 0
      ((show (𝟙_ X.Modules) ⟶ symPow V 0 from
        (SheafOfModules.symmetricPowerZeroIso X.sheaf).inv.app V).app W (1 : Γ(X,W))) = _
    rw [read_zero, map_one, pow_zero]
  | succ n ih =>
    let a : L ⟶ symPow V 1 := i ≫ (SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app V
    let b := nativeLinePowerMap i n
    let m : symPow V 1 ⊗ symPow V n ⟶ symPow V (1+n) :=
      SheafOfModules.symmetricPowerMul V 1 n
    let c : symPow V (1+n) ⟶ symPow V (n+1) :=
      eqToHom (congrArg (symPow V) (Nat.add_comm 1 n))
    change nativeHomogeneousRead V hW (n+1)
      (((a ▷ tensorPow L n) ≫ (symPow V 1 ◁ b) ≫ m ≫ c).app W
        (tmulRight L (tensorPowSection e n) e)) = _
    simp only [Hom.comp_app, ConcreteCategory.comp_apply, whiskerRight_app_tmulRight,
      whiskerLeft_app_tmulRight]
    have ha : nativeHomogeneousRead V hW 1 (a.app W e) =
        SymmetricAlgebra.ι Γ(X, W) ((sectionsFunctor W).obj V) (i.app W e) :=
      read_one V hW (i.app W e)
    calc
      _ = nativeHomogeneousRead V hW (1+n) (m.app W
        (tmulRight (symPow V 1) (b.app W (tensorPowSection e n)) (a.app W e))) :=
        read_degree_transport V hW (Nat.add_comm 1 n) _
      _ = nativeHomogeneousRead V hW 1 (a.app W e) *
          nativeHomogeneousRead V hW n (b.app W (tensorPowSection e n)) :=
        read_mul V hW 1 n _ _
      _ = _ := by
        have hb : nativeHomogeneousRead V hW n (b.app W (tensorPowSection e n)) =
            SymmetricAlgebra.ι Γ(X,W) ((sectionsFunctor W).obj V) (i.app W e)^n := ih
        rw [ha, hb, pow_succ']

/-- The actual monomial source line, with the manuscript's index
counting the second labelled line. -/
abbrev binaryMonomialLine (L₀ L₁ : X.Modules) (n : ℕ) (j : Fin (n+1)) : X.Modules :=
  tensorPow L₀ (n-j.val) ⊗ tensorPow L₁ j.val

theorem actual_native_binary_monomial_line_invertible
    (L₀ L₁ : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L₀]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L₁]
    (n : ℕ) (j : Fin (n+1)) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (binaryMonomialLine L₀ L₁ n j) :=
  TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_tensorObj _ _

/-- The actual inclusion of the j-th monomial line into Sym^n V.
It uses the selected line inclusions and native multiplication. -/
def binaryMonomialMap {L₀ L₁ V : X.Modules}
    (i₀ : L₀ ⟶ V) (i₁ : L₁ ⟶ V) (n : ℕ) (j : Fin (n+1)) :
    binaryMonomialLine L₀ L₁ n j ⟶ symPow V n :=
  ((nativeLinePowerMap i₀ (n-j.val)) ▷ tensorPow L₁ j.val) ≫
    (symPow V (n-j.val) ◁ nativeLinePowerMap i₁ j.val) ≫
    SheafOfModules.symmetricPowerMul V (n-j.val) j.val ≫
      eqToHom (congrArg (symPow V) (Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)))

/-- The literal homogeneous readback of the true binary monomial
arrow. The two exponents and label order are the original ones. -/
theorem actual_native_binary_monomial_map_readback
    {L₀ L₁ V : X.Modules} [V.IsQuasicoherent]
    (i₀ : L₀ ⟶ V) (i₁ : L₁ ⟶ V)
    {W : X.Opens} (hW : IsAffineOpen W)
    (e₀ : Γ(L₀,W)) (e₁ : Γ(L₁,W)) (n : ℕ) (j : Fin (n+1)) :
    nativeHomogeneousRead V hW n ((binaryMonomialMap i₀ i₁ n j).app W
      (tmulRight (tensorPow L₀ (n-j.val)) (tensorPowSection e₁ j.val)
        (tensorPowSection e₀ (n-j.val)))) =
      SymmetricAlgebra.ι Γ(X,W) ((sectionsFunctor W).obj V) (i₁.app W e₁) ^ j.val *
      SymmetricAlgebra.ι Γ(X,W) ((sectionsFunctor W).obj V) (i₀.app W e₀) ^ (n-j.val) := by
  let a := nativeLinePowerMap i₀ (n-j.val)
  let b := nativeLinePowerMap i₁ j.val
  let m : symPow V (n-j.val) ⊗ symPow V j.val ⟶ symPow V ((n-j.val)+j.val) :=
    SheafOfModules.symmetricPowerMul V (n-j.val) j.val
  let h : (n-j.val)+j.val = n := Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)
  let c : symPow V ((n-j.val)+j.val) ⟶ symPow V n :=
    eqToHom (congrArg (symPow V) h)
  change nativeHomogeneousRead V hW n
    (((a ▷ tensorPow L₁ j.val) ≫ (symPow V (n-j.val) ◁ b) ≫ m ≫ c).app W
      (tmulRight (tensorPow L₀ (n-j.val)) (tensorPowSection e₁ j.val)
        (tensorPowSection e₀ (n-j.val)))) = _
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, whiskerRight_app_tmulRight,
    whiskerLeft_app_tmulRight]
  calc
    _ = nativeHomogeneousRead V hW ((n-j.val)+j.val) (m.app W
      (tmulRight (symPow V (n-j.val)) (b.app W (tensorPowSection e₁ j.val))
        (a.app W (tensorPowSection e₀ (n-j.val))))) :=
      read_degree_transport V hW h _
    _ = nativeHomogeneousRead V hW (n-j.val) (a.app W (tensorPowSection e₀ (n-j.val))) *
        nativeHomogeneousRead V hW j.val (b.app W (tensorPowSection e₁ j.val)) :=
      read_mul V hW (n-j.val) j.val _ _
    _ = _ := (congrArg₂ (· * ·)
      (actual_native_line_power_map_readback i₀ hW e₀ (n-j.val))
      (actual_native_line_power_map_readback i₁ hW e₁ j.val)).trans (mul_comm _ _)

end
end EPI.NativeThickLineMonomials
