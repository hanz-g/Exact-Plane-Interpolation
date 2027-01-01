import TauCeti.AlgebraicGeometry.Modules.Differentials.ProjectiveSpace

/-! Paper I, Proposition 2.6. Euler coordinates on a standard chart. -/
namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite HomogeneousLocalization TauCeti.SymmetricAlgebra
open TauCeti.AlgebraicGeometry
open Module.Basis
universe u

variable {K : Type u} [CommRing K] {M : Type u} [AddCommGroup M] [Module K M]
  {n : ℕ} (b : Module.Basis (Fin (n+1)) K M)

local notation "𝒮" => homogeneousSubmodule K M
local notation "ℙ" => Proj (homogeneousSubmodule K M)
local notation "ιₛ" => _root_.SymmetricAlgebra.ι K M
local notation "Ω₁" => Scheme.relativeDifferentials K ℙ

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license. Chart routines adapted from
TauCeti.AlgebraicGeometry.Modules.Differentials.ProjectiveSpace;
the basis keeps the original coordinate labels off the pivot.
-/
/-- The coordinate `b a` is a linear form. -/
theorem ι_mem (a : Fin (n + 1)) : ιₛ (b a) ∈ 𝒮 1 :=
  ι_mem_homogeneousSubmodule K M (b a)

/-- The standard chart `D₊(b a)`. -/
abbrev chart (a : Fin (n + 1)) : (ℙ).Opens :=
  Proj.basicOpen 𝒮 (ιₛ (b a))

theorem isAffineOpen_chart (a : Fin (n + 1)) : IsAffineOpen (chart b a) :=
  Proj.isAffineOpen_basicOpen 𝒮 _ (ι_mem b a) one_pos

theorem iSup_chart : ⨆ a, chart b a = ⊤ :=
  iSup_basicOpen_ι_eq_top K M b b.span_eq

/-- The coordinate ratio `b j / b a`, restricted to an open contained in the chart `D₊(b a)`. -/
def ratio (a j : Fin (n + 1)) {V : (ℙ).Opens} (h : V ≤ chart b a) : Γ(ℙ, V) :=
  (ℙ).presheaf.map (homOfLE h).op
    (Proj.awayToSection 𝒮 (ιₛ (b a)) (awayLinearMap K (b a) (b j)))

theorem val_ratio (a j : Fin (n + 1)) {V : (ℙ).Opens} (h : V ≤ chart b a) (x : V) :
    ((ratio b a j h).val x).val = Localization.mk (ιₛ (b j)) ⟨ιₛ (b a), h x.property⟩ := by
  rw [ratio, awayLinearMap_apply]
  -- `erw`: the restricted section is evaluated at `x` through the inclusion `V ≤ D₊(b a)`, which
  -- is visible only after unfolding the restriction map of the structure sheaf of `Proj`.
  erw [Proj.val_awayToSection_mk_apply]
  simp only [pow_one]

theorem ratio_self (a : Fin (n + 1)) {V : (ℙ).Opens} (h : V ≤ chart b a) :
    ratio b a a h = 1 := by
  rw [ratio, awayLinearMap_self, map_one, map_one]

theorem ratio_mul (a c j : Fin (n + 1)) {V : (ℙ).Opens} (ha : V ≤ chart b a)
    (hc : V ≤ chart b c) : ratio b a c ha * ratio b c j hc = ratio b a j ha := by
  -- Sections of `Proj` are functions to the homogeneous localizations, multiplied pointwise.
  refine Proj.ext _ _ _ <| funext fun (x : V) ↦ (Proj.mul_apply _ _ _ x).trans ?_
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, val_ratio, val_ratio, val_ratio, Localization.mk_mul]
  -- Cross multiplication compares products of the same homogeneous coordinates.
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by
    simp only [Submonoid.coe_mul]
    ring))

theorem res_ratio (a j : Fin (n + 1)) {V W : (ℙ).Opens} (f : W ⟶ V) (h : V ≤ chart b a) :
    (ℙ).presheaf.map f.op (ratio b a j h) = ratio b a j (f.le.trans h) := by
  rw [ratio, ratio, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

section
variable {S : Type u} [CommRing S] [Algebra K S] {J : Type}
  (e : MvPolynomial J K ≃ₐ[K] S)

def polynomialBasis : Module.Basis J S Ω[S⁄K] := by
  let A := MvPolynomial J K
  letI : Algebra A S := e.toAlgHom.toAlgebra
  haveI : IsScalarTower K A S := IsScalarTower.of_algHom e.toAlgHom
  let e' : A ≃ₐ[A] S := AlgEquiv.ofCommutes e.toRingEquiv (fun _ ↦ rfl)
  haveI : Algebra.FormallyEtale A S := Algebra.FormallyEtale.of_equiv e'
  exact ((KaehlerDifferential.mvPolynomialBasis K J).baseChange S).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A S)

theorem polynomialBasis_apply (j : J) :
    polynomialBasis e j = KaehlerDifferential.D K S (e (MvPolynomial.X j)) := by
  simp only [polynomialBasis, Module.Basis.map_apply,
    Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, RingHom.algebraMap_toAlgebra]
  exact one_smul S (KaehlerDifferential.D K S _)
end

def exteriorD (K : Type u) [CommRing K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    {U : X.Opens} (x : Γ(X,U)) : Γ(X.relativeDifferentials K, U) :=
  (X.universalDerivation K).d x

section
variable {X : Scheme.{u}} [X.Over (Spec (.of K))] (U : X.affineOpens)
  {J : Type} (e : letI : Algebra K Γ(X,U) :=
       ((X.baseRingToStructurePresheaf K).app (op U.val)).hom.toAlgebra
     MvPolynomial J K ≃ₐ[K] Γ(X,U))

def coordinateBasis : Module.Basis J Γ(X,U) Γ(X.relativeDifferentials K, U) := by
  letI : Algebra K Γ(X,U) := ((X.baseRingToStructurePresheaf K).app (op U.val)).hom.toAlgebra
  exact (polynomialBasis e).map (relativeDifferentialsSectionsEquiv K X U)

theorem coordinateBasis_apply (j : J) :
    coordinateBasis U e j = (X.universalDerivation K).d (e (MvPolynomial.X j)) := by
  simp only [coordinateBasis,Module.Basis.map_apply,polynomialBasis_apply]
  exact relativeDifferentialsSectionsEquiv_D K X U (e (MvPolynomial.X j))
theorem coordinates (r : J → Γ(X,U))
    (h : ∀ i, e (MvPolynomial.X i) = r i) :
    ∃ z : Module.Basis J Γ(X,U) Γ(X.relativeDifferentials K, U),
      ∀ i, z i = exteriorD K X (r i) :=
  ⟨coordinateBasis U e, fun i => (coordinateBasis_apply U e i).trans
    (congrArg (X.universalDerivation K).d (h i))⟩
end

/-- The differentials of the coordinate ratios form a basis of the differentials on the chart
`D₊(b a)`, on the non-pivot indices. -/
theorem chart_basis_exists (a : Fin (n + 1)) :
    ∃ z : Module.Basis {j : Fin (n+1) // j ≠ a} Γ(ℙ, chart b a)
      Γ((ℙ).relativeDifferentials K, chart b a),
      ∀ m, z m = exteriorD K ℙ (ratio b a m.val le_rfl) := by
  refine coordinates (K:=K) (X:=ℙ) ⟨chart b a, isAffineOpen_chart b a⟩
    (b.mvPolynomialEquivBasicOpen a) (fun m => ratio b a m.val le_rfl) ?_
  intro m
  exact (b.mvPolynomialEquivBasicOpen_X a m).trans
    (ConcreteCategory.congr_hom ((ℙ).presheaf.map_id (op (chart b a))) _).symm

def chartDifferentialBasis (a : Fin (n + 1)) := (chart_basis_exists b a).choose

theorem chartDifferentialBasis_apply (a : Fin (n + 1)) (m : {j : Fin (n+1) // j ≠ a}) :
    chartDifferentialBasis b a m =
      exteriorD K ℙ (ratio b a m.val le_rfl) :=
  (chart_basis_exists b a).choose_spec m

end
end EPI.Incidence.PlaneMotion
