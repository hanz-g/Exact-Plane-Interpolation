module

public import EPINativeSymmetricLineSheafMul
public import EPINativeSymmetricLineQuotient
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
import all EPINativeSymmetricSheafPureAffine
import all TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
import all TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import all TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import all TauCeti.Algebra.Category.ModuleCat.SymmetricPower.Basic
import all TauCeti.Algebra.Category.ModuleCat.SymmetricPower.Mul

public section

/-! Global exactness of the canonical symmetric-power sequence for a
locally split subline. An adapted affine basis consists of actual sections
of the given line and the given middle sheaf, not new local schemes.
The proof first computes the actual maps on each basis open, then detects
the three exactness properties on that same basis. -/
namespace EPI.NativeSymmetricLineSheaf
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineQuotient
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u v w
variable {X : Scheme.{u}} {L V W : X.Modules} [V.IsQuasicoherent] [W.IsQuasicoherent]

/-- The actual symmetric-power map, with its scheme-module category
specified so subsequent section maps have the correct carrier. -/
abbrev nativeSymMap (q : V ⟶ W) (d : ℕ) : symPow V d ⟶ symPow W d :=
  (SheafOfModules.symmetricPower X.sheaf d).map q

/-- Exactness on an actual affine open on which L has a frame e,
the image j(e) belongs to an adapted basis of V, and q is
the actual quotient on the sections by this image. -/
theorem actual_native_symmetric_line_sheaf_affine_exact
    (j : L ⟶ V) (q : V ⟶ W) {U : X.Opens} (hU : IsAffineOpen U)
    {I : Type w} (b : Module.Basis I Γ(X, U) ((sectionsFunctor U).obj V)) (i : I)
    (e : Γ(L, U)) (hj : j.app U e = b i)
    (he : ∀ (Z : X.Opens) (f : Z ⟶ U),
      Function.Bijective fun r : Γ(X, Z) ↦ r • L.presheaf.map f.op e)
    (hq : Function.Surjective ((sectionsFunctor U).map q).hom)
    (hk : LinearMap.ker ((sectionsFunctor U).map q).hom = Submodule.span Γ(X, U) {b i})
    (n : ℕ) :
    Function.Injective ((actual_native_symmetric_line_sheaf_mul j n).app U) ∧
    Function.Exact ((actual_native_symmetric_line_sheaf_mul j n).app U)
      ((nativeSymMap q (n + 1)).app U) ∧
    Function.Surjective ((nativeSymMap q (n + 1)).app U) := by
  let f := (actual_native_symmetric_line_sheaf_mul j n).app U
  let g := (nativeSymMap q (n + 1)).app U
  let A := (sectionsFunctor U).obj V
  let t := actual_native_symmetric_line_mul b i n
  let s := ModuleCat.symmetricPower.map ((sectionsFunctor U).map q) (n + 1)
  let E : A.symmetricPower n → Γ(symPow V n ⊗ L, U) := fun x ↦
    tmulRight (symPow V n) (L := L) (U := U) e
      (show Γ(symPow V n, U) from (V.symmetricPowerSectionsIso hU n).hom x)
  let F := (V.symmetricPowerSectionsIso hU (n + 1)).hom
  let G := (W.symmetricPowerSectionsIso hU (n + 1)).hom
  have hE : Function.Bijective E :=
    (bijective_tmulRight (symPow V n) (L := L) e he).comp
      (V.symmetricPowerSectionsIso hU n).toLinearEquiv.bijective
  have hF : Function.Bijective F := (V.symmetricPowerSectionsIso hU (n + 1)).toLinearEquiv.bijective
  have hG : Function.Bijective G := (W.symmetricPowerSectionsIso hU (n + 1)).toLinearEquiv.bijective
  have hG₀ : G (0 : ((sectionsFunctor U).obj W).symmetricPower (n + 1)) = 0 :=
    G.hom.map_zero
  have hlocal := actual_native_symmetric_line_quotient_exact b i ((sectionsFunctor U).map q) hq hk n
  have hf (x : A.symmetricPower n) : f (E x) = F (t x) := by
    let y := (ModuleCat.symmetricPower.iso₁ A).inv (j.app U e)
    have ht : ModuleCat.symmetricPower.mul A n 1 (x ⊗ₜ y) = t x := by
      apply Subtype.ext
      change (ModuleCat.symmetricPower.mul A n 1 (x ⊗ₜ y)).val = (t x).val
      exact (ModuleCat.symmetricPower.coe_mul_tmul A x y).trans
        ((congrArg (fun z ↦ x.val * z)
          ((ModuleCat.symmetricPower.coe_iso₁_inv_apply A (j.app U e)).trans
            (congrArg (SymmetricAlgebra.ι Γ(X, U) A) hj))).trans
          (actual_native_symmetric_line_mul_coe b i n x).symm)
    exact (actual_native_symmetric_line_sheaf_mul_affine j hU n e x).trans
      (congrArg F ht)
  have hg (y : A.symmetricPower (n + 1)) : g (F y) = G (s y) :=
    (ConcreteCategory.congr_hom
      (V.symmetricPowerSectionsIso_hom_naturality q hU (n + 1)) y).symm
  change Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g
  refine ⟨?_, ?_, ?_⟩
  · intro a b' h
    obtain ⟨x, rfl⟩ := hE.2 a
    obtain ⟨y, rfl⟩ := hE.2 b'
    exact congrArg E (hlocal.1 (hF.1 ((hf x).symm.trans (h.trans (hf y)))))
  · intro y
    obtain ⟨z, rfl⟩ := hF.2 y
    constructor
    · intro hz
      have hsz : s z = 0 := hG.1 ((hg z).symm.trans (hz.trans hG₀.symm))
      obtain ⟨x, hx⟩ := (hlocal.2.1 z).mp hsz
      exact ⟨E x, (hf x).trans (congrArg F hx)⟩
    · rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := hE.2 x
      have htz : t a = z := hF.1 ((hf a).symm.trans hx)
      exact (hg z).trans ((congrArg G ((hlocal.2.1 z).mpr ⟨a, htz⟩)).trans hG₀)
  · intro y
    obtain ⟨z, rfl⟩ := hG.2 y
    obtain ⟨x, hx⟩ := hlocal.2.2 z
    exact ⟨F x, (hg x).trans (congrArg G hx)⟩

/-- The canonical short exact sequence of the actual native sheaves
Sym^n(V) tensor L, Sym^(n+1)(V), and Sym^(n+1)(W),
in the displayed tensor order.
A genuine adapted affine basis of the original line inclusion and quotient
suffices. No exactness of the desired symmetric-power sequence is assumed. -/
theorem actual_native_symmetric_line_sheaf_shortExact
    (j : L ⟶ V) (q : V ⟶ W)
    {κ : Type v} (U : κ → X.Opens) (hB : TopologicalSpace.Opens.IsBasis (Set.range U))
    (hU : ∀ a, IsAffineOpen (U a)) (I : κ → Type w)
    (b : ∀ a, Module.Basis (I a) Γ(X, U a) ((sectionsFunctor (U a)).obj V))
    (i : ∀ a, I a) (e : ∀ a, Γ(L, U a)) (hj : ∀ a, j.app (U a) (e a) = b a (i a))
    (he : ∀ a (Z : X.Opens) (f : Z ⟶ U a),
      Function.Bijective fun r : Γ(X, Z) ↦ r • L.presheaf.map f.op (e a))
    (hq : ∀ a, Function.Surjective ((sectionsFunctor (U a)).map q).hom)
    (hk : ∀ a, LinearMap.ker ((sectionsFunctor (U a)).map q).hom =
      Submodule.span Γ(X, U a) {b a (i a)}) (n : ℕ) :
    ∃ hz : actual_native_symmetric_line_sheaf_mul j n ≫ nativeSymMap q (n + 1) = 0,
      (ShortComplex.mk (actual_native_symmetric_line_sheaf_mul j n)
        (nativeSymMap q (n + 1)) hz).ShortExact := by
  let f := actual_native_symmetric_line_sheaf_mul j n
  let g := nativeSymMap q (n + 1)
  have hloc (a : κ) := actual_native_symmetric_line_sheaf_affine_exact j q
    (hU a) (b a) (i a) (e a) (hj a) (he a) (hq a) (hk a) n
  have hz : f ≫ g = 0 := by
    apply TauCeti.SheafOfModules.hom_ext_of_isBasis hB
    intro a x
    change g.app (U a) (f.app (U a) x) = 0
    exact ((hloc a).2.1 (f.app (U a) x)).mpr ⟨x, rfl⟩
  have hm : Mono f := ⟨by
    intro Z a b' hab
    apply TauCeti.SheafOfModules.hom_ext_of_isBasis hB
    intro c x
    apply (hloc c).1
    exact ConcreteCategory.congr_hom
      (congrArg (fun t : Z ⟶ symPow V (n + 1) ↦ t.app (U c)) hab) x⟩
  have hg : Epi g := Hom.epi_of_surjective_app_of_isBasis g hB (fun a ↦ (hloc a).2.2)
  let S : ShortComplex X.Modules := ShortComplex.mk f g hz
  refine ⟨hz, {mono_f := hm, epi_g := hg, exact := ?_}⟩
  apply S.exact_of_isBasis_sectionsFunctor hB
  rintro _ ⟨a, rfl⟩
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  exact ((hloc a).2.1 x).mp hx

end
end EPI.NativeSymmetricLineSheaf
