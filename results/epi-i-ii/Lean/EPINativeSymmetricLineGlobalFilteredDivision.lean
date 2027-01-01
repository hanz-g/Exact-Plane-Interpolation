module

public import EPINativeSymmetricLineSheafExact
public import EPINativeSymmetricLineFilteredDivision
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import all EPINativeSymmetricSheafPureAffine
import all EPINativeSymmetricLineSheafMul
import all EPINativeSymmetricLineQuotient
import all TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
import all TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import all TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import all TauCeti.Algebra.Category.ModuleCat.SymmetricPower.Basic

public section
namespace EPI.NativeSymmetricLineGlobalFilteredDivision
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineFilteredDivision
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u v w
variable {X : Scheme.{u}} {D V W : X.Modules} [V.IsQuasicoherent] [W.IsQuasicoherent]

/-! Actual twisted global filtered kernel on the very same divisor.
The chosen affine U a₀ is a fixed member of the genuine adapted basis,
and hread is the actual restriction through the canonical tensor maps.
No exactness of a filtered complex is assumed. -/
theorem actual_native_symmetric_line_twisted_global_filtered_division
    (j : D ⟶ V) (q : V ⟶ W)
    {κ : Type v} (U : κ → X.Opens) (hB : TopologicalSpace.Opens.IsBasis (Set.range U))
    (hU : ∀ a, IsAffineOpen (U a)) (I : κ → Type w)
    (b : ∀ a, Module.Basis (I a) Γ(X, U a) ((sectionsFunctor (U a)).obj V))
    (i : ∀ a, I a) (e : ∀ a, Γ(D, U a)) (hj : ∀ a, j.app (U a) (e a) = b a (i a))
    (he : ∀ a (Z : X.Opens) (f : Z ⟶ U a),
      Function.Bijective fun r : Γ(X, Z) ↦ r • D.presheaf.map f.op (e a))
    (hq : ∀ a, Function.Surjective ((sectionsFunctor (U a)).map q).hom)
    (hk : ∀ a, LinearMap.ker ((sectionsFunctor (U a)).map q).hom =
      Submodule.span Γ(X, U a) {b a (i a)})
    (a₀ : κ) [DecidableEq (I a₀)] (T : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (τ : Γ(T.obj, U a₀))
    (hτ : ∀ (Z : X.Opens) (f : Z ⟶ U a₀),
      Function.Bijective fun r : Γ(X, Z) ↦ r • T.obj.presheaf.map f.op τ)
    (J : Ideal Γ(X, U a₀)) (orders : ℕ → ℕ) (n : ℕ)
    (s : Γ(symPow V (n + 1) ⊗ T.obj, ⊤))
    (z : ((sectionsFunctor (U a₀)).obj V).symmetricPower (n + 1))
    (hq₀ : ((nativeSymMap q (n + 1)) ▷ T.obj).app (⊤ : X.Opens) s = 0)
    (hread : (symPow V (n + 1) ⊗ T.obj).presheaf.map (U a₀).leTop.op s =
      tmulRight (symPow V (n + 1)) (L := T.obj) (U := U a₀) τ
        (show Γ(symPow V (n + 1), U a₀) from (V.symmetricPowerSectionsIso (hU a₀) (n + 1)).hom z))
    (hwt : ∀ t : Sym (I a₀) (n + 1),
      ((b a₀).symmetricAlgebraHomogeneous (n + 1)).repr z t ∈
        J ^ (orders ((t : Multiset (I a₀)).count (i a₀)))) :
    ∃! w : Γ((symPow V n ⊗ D) ⊗ T.obj, ⊤),
      ((actual_native_symmetric_line_sheaf_mul j n) ▷ T.obj).app (⊤ : X.Opens) w = s ∧
      ∃ x : ((sectionsFunctor (U a₀)).obj V).symmetricPower n,
        actual_native_symmetric_line_mul (b a₀) (i a₀) n x = z ∧
        (∀ t : Sym (I a₀) n,
          ((b a₀).symmetricAlgebraHomogeneous n).repr x t ∈
            J ^ (orders ((t : Multiset (I a₀)).count (i a₀) + 1))) ∧
        tmulRight (symPow V n ⊗ D) (L := T.obj) (U := U a₀) τ
          (tmulRight (symPow V n) (L := D) (U := U a₀) (e a₀)
            (show Γ(symPow V n, U a₀) from (V.symmetricPowerSectionsIso (hU a₀) n).hom x)) =
          ((symPow V n ⊗ D) ⊗ T.obj).presheaf.map (U a₀).leTop.op w := by
  let f := actual_native_symmetric_line_sheaf_mul j n
  let g := nativeSymMap q (n + 1)
  obtain ⟨hz, hS⟩ := actual_native_symmetric_line_sheaf_shortExact
    j q U hB hU I b i e hj he hq hk n
  let S : ShortComplex X.Modules := ShortComplex.mk f g hz
  let ST := S.map (tensorRight T.obj)
  have : (tensorRight T.obj).IsEquivalence := by
    rw [← T.tensorRightDualEquivalence_inverse]
    infer_instance
  have hST : ST.ShortExact := hS.map_of_exact (tensorRight T.obj)
  let fT : (symPow V n ⊗ D) ⊗ T.obj ⟶ symPow V (n + 1) ⊗ T.obj := f ▷ T.obj
  let gT : symPow V (n + 1) ⊗ T.obj ⟶ symPow W (n + 1) ⊗ T.obj := g ▷ T.obj
  have : Mono fT := hST.mono_f
  have hmono (B : X.Opens) : Function.Injective (fT.app B) :=
    (ModuleCat.mono_iff_injective ((sectionsFunctor B).map fT)).mp
      ((sectionsFunctor B).map_mono fT)
  have hΓ := hST.exact.map_of_mono_of_preservesKernel
    (sectionsFunctor (⊤ : X.Opens)) hST.mono_f inferInstance
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp hΓ s hq₀
  change fT.app (⊤ : X.Opens) w = s at hw
  let A := U a₀
  let r := (U a₀).leTop
  let Vₐ := (sectionsFunctor A).obj V
  let Wₐ := (sectionsFunctor A).obj W
  let p := ModuleCat.symmetricPower.map ((sectionsFunctor A).map q) (n + 1)
  let outV : Vₐ.symmetricPower (n + 1) → Γ(symPow V (n + 1) ⊗ T.obj, A) := fun y ↦
    tmulRight (symPow V (n + 1)) (L := T.obj) (U := A) τ
      (show Γ(symPow V (n + 1), A) from (V.symmetricPowerSectionsIso (hU a₀) (n + 1)).hom y)
  let outW : Wₐ.symmetricPower (n + 1) → Γ(symPow W (n + 1) ⊗ T.obj, A) := fun y ↦
    tmulRight (symPow W (n + 1)) (L := T.obj) (U := A) τ
      (show Γ(symPow W (n + 1), A) from (W.symmetricPowerSectionsIso (hU a₀) (n + 1)).hom y)
  have hiW : Function.Injective outW :=
    (bijective_tmulRight (symPow W (n + 1)) (L := T.obj) τ hτ).1.comp
      (W.symmetricPowerSectionsIso (hU a₀) (n + 1)).toLinearEquiv.injective
  have hWzero : outW 0 = 0 := by
    have h₀ : (W.symmetricPowerSectionsIso (hU a₀) (n + 1)).hom
        (0 : Wₐ.symmetricPower (n + 1)) = 0 :=
      (W.symmetricPowerSectionsIso (hU a₀) (n + 1)).hom.hom.map_zero
    change tmulRight (symPow W (n + 1)) (L := T.obj) (U := A) τ
      ((W.symmetricPowerSectionsIso (hU a₀) (n + 1)).hom 0) = 0
    exact (congrArg (fun a : Γ(symPow W (n + 1), A) ↦
      tmulRight (symPow W (n + 1)) (L := T.obj) (U := A) τ a) h₀).trans
      (tmulRight (symPow W (n + 1)) (L := T.obj) (U := A) τ).map_zero
  have hqRead : g.app A ((V.symmetricPowerSectionsIso (hU a₀) (n + 1)).hom z) =
      (W.symmetricPowerSectionsIso (hU a₀) (n + 1)).hom (p z) :=
    (ConcreteCategory.congr_hom
      (V.symmetricPowerSectionsIso_hom_naturality q (hU a₀) (n + 1)) z).symm
  have hqp : gT.app A (outV z) = outW (p z) :=
    (whiskerRight_app_tmulRight (F := symPow V (n + 1)) g τ
      ((V.symmetricPowerSectionsIso (hU a₀) (n + 1)).hom z)).trans
      (congrArg (fun a : Γ(symPow W (n + 1), A) ↦
        tmulRight (symPow W (n + 1)) (L := T.obj) τ a) hqRead)
  have hqA : gT.app A ((symPow V (n + 1) ⊗ T.obj).presheaf.map r.op s) = 0 := by
    rw [Hom.naturality_apply]
    change gT.app (⊤ : X.Opens) s = 0 at hq₀
    rw [hq₀, map_zero]
  have hpz : p z = 0 := hiW
    (hqp.symm.trans ((congrArg (fun y ↦ gT.app A y) hread).symm.trans (hqA.trans hWzero.symm)))
  obtain ⟨x, ⟨hx, hxwt⟩, _⟩ :=
    (actual_native_symmetric_line_filtered_quotient_division
      (b a₀) (i a₀) ((sectionsFunctor A).map q) (hq a₀) (hk a₀) J orders n z).mp ⟨hpz, hwt⟩
  let xD : Γ(symPow V n ⊗ D, A) :=
    tmulRight (symPow V n) (L := D) (U := A) (e a₀)
      (show Γ(symPow V n, A) from (V.symmetricPowerSectionsIso (hU a₀) n).hom x)
  let xT : Γ((symPow V n ⊗ D) ⊗ T.obj, A) :=
    tmulRight (symPow V n ⊗ D) (L := T.obj) (U := A) τ xD
  let y : Vₐ.symmetricPower 1 := (ModuleCat.symmetricPower.iso₁ Vₐ).inv (j.app A (e a₀))
  let y₀ : Vₐ.symmetricPower 1 :=
    ⟨SymmetricAlgebra.ι Γ(X, A) Vₐ (b a₀ (i a₀)),
      TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Γ(X, A) Vₐ (b a₀ (i a₀))⟩
  have hy : y = y₀ := by
    apply Subtype.ext
    exact (ModuleCat.symmetricPower.coe_iso₁_inv_apply Vₐ _).trans
      (congrArg (SymmetricAlgebra.ι Γ(X, A) Vₐ) (hj a₀))
  have hmul : ModuleCat.symmetricPower.mul Vₐ n 1 (x ⊗ₜ y) = z :=
    (congrArg (fun t ↦ ModuleCat.symmetricPower.mul Vₐ n 1 (x ⊗ₜ t)) hy).trans hx
  have hfD : f.app A xD = (V.symmetricPowerSectionsIso (hU a₀) (n + 1)).hom z :=
    (actual_native_symmetric_line_sheaf_mul_affine j (hU a₀) n (e a₀) x).trans
      (congrArg (fun t ↦ (V.symmetricPowerSectionsIso (hU a₀) (n + 1)).hom t) hmul)
  have hfT : fT.app A xT = outV z :=
    (whiskerRight_app_tmulRight (F := symPow V n ⊗ D) f τ xD).trans
      (congrArg (fun a : Γ(symPow V (n + 1), A) ↦
        tmulRight (symPow V (n + 1)) (L := T.obj) τ a) hfD)
  have hres : fT.app A (((symPow V n ⊗ D) ⊗ T.obj).presheaf.map r.op w) =
      (symPow V (n + 1) ⊗ T.obj).presheaf.map r.op s :=
    (Hom.naturality_apply fT r w).trans (congrArg
      (fun t ↦ (symPow V (n + 1) ⊗ T.obj).presheaf.map r.op t) hw)
  have hxT : xT = ((symPow V n ⊗ D) ⊗ T.obj).presheaf.map r.op w :=
    hmono A (hfT.trans (hread.symm.trans hres.symm))
  refine ⟨w, ⟨hw, x, hx, hxwt, hxT⟩, ?_⟩
  intro w' hw'
  exact hmono (⊤ : X.Opens) (hw'.1.trans hw.symm)

end
end EPI.NativeSymmetricLineGlobalFilteredDivision
