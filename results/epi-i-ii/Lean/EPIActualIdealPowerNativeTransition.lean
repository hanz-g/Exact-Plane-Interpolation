import EPIActualOpenModuleCompatibleBasis

/-! The actual power generators of an included ideal module respect
the scalar change of its principal equations on the same overlap. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualIdealRegularFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
namespace EPI.ActualIdealPowerNativeTransition
universe u
variable {X : Scheme.{u}}
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_ideal_native_frame_gives_regular_principal (I : X.IdealSheafData)
    (U : X.affineOpens) (e : O U.val.toScheme ≅ I.sheaf.restrict U.val.ι) :
    let s := ambientCompatibleFrameSection I.sheaf U.val e
    let a : Γ(X,U.val) := I.sheafι.app U.val s
    IsRegular a ∧ I.ideal U = Ideal.span (Set.singleton a) := by
  let s := ambientCompatibleFrameSection I.sheaf U.val e
  let a : Γ(X,U.val) := I.sheafι.app U.val s
  have hb := ambientCompatibleFrameSection_bijective I.sheaf U.val e U.val le_rfl
  have hId : (homOfLE (le_rfl : U.val ≤ U.val)).op = 𝟙 (op U.val) := Subsingleton.elim _ _
  have hi : I.sheaf.presheaf.map (homOfLE (le_rfl : U.val ≤ U.val)).op s = s :=
    (congrArg (fun j : op U.val ⟶ op U.val => I.sheaf.presheaf.map j s) hId).trans
      (ConcreteCategory.congr_hom (I.sheaf.presheaf.map_id (op U.val)) s)
  rw [hi] at hb
  have hMul (r : Γ(X,U.val)) : I.sheafι.app U.val (r • s) = r*a :=
    Scheme.Modules.Hom.app_smul I.sheafι r s
  have ha : a ∈ I.ideal U :=
    (I.sections_eq_ideal U) ▸ I.sheafι_app_mem U.val s
  refine ⟨(Commute.isRegular_iff (fun r => mul_comm a r)).mpr ?_, le_antisymm ?_ ?_⟩
  · intro r z he
    apply hb.1
    apply I.sheafι_app_injective U.val
    have he' : r * a = z * a := (mul_comm r a).trans (he.trans (mul_comm a z))
    exact (hMul r).trans (he'.trans (hMul z).symm)
  · intro r hr
    have hr' : r ∈ I.sections U.val := (I.sections_eq_ideal U).symm ▸ hr
    let z := I.sectionMk r hr'
    obtain ⟨c,hc⟩ := hb.2 z
    have H : c*a = r := (hMul c).symm.trans
      ((congrArg (I.sheafι.app U.val).hom hc).trans (I.sheafι_app_sectionMk r hr'))
    exact Ideal.mem_span_singleton'.mpr ⟨c,H⟩
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)

theorem actual_power_ideal_equation (I : X.IdealSheafData) (U : X.affineOpens) (g : Γ(X,U.val))
    (h : I.ideal U = Ideal.span (Set.singleton g)) (m : ℕ) :
    (I^m).ideal U = Ideal.span (Set.singleton (g^m)) := by
  change (I.ideal U)^m = _
  rw [h]
  exact Ideal.span_singleton_pow g m

abbrev actualPowerIdealGeneratorSection (I : X.IdealSheafData) (U : X.affineOpens) (g : Γ(X,U.val))
    (h : I.ideal U = Ideal.span (Set.singleton g)) (m : ℕ) : Γ((I^m).sheaf,U.val) :=
  generatorSection (I^m) U (g^m) (actual_power_ideal_equation I U g h m)

theorem actual_power_ideal_generator_transition
    (I : X.IdealSheafData) (U₀ U₁ : X.affineOpens) (V : X.Opens)
    (h₀ : V ≤ U₀.val) (h₁ : V ≤ U₁.val)
    (g₀ : Γ(X,U₀.val)) (g₁ : Γ(X,U₁.val))
    (hg₀ : I.ideal U₀ = Ideal.span (Set.singleton g₀))
    (hg₁ : I.ideal U₁ = Ideal.span (Set.singleton g₁))
    (r : Γ(X,V)) (m : ℕ)
    (hr : X.presheaf.map (homOfLE h₁).op g₁ = r * X.presheaf.map (homOfLE h₀).op g₀) :
    (I^m).sheaf.presheaf.map (homOfLE h₁).op (actualPowerIdealGeneratorSection I U₁ g₁ hg₁ m) =
      r^m • (I^m).sheaf.presheaf.map (homOfLE h₀).op (actualPowerIdealGeneratorSection I U₀ g₀ hg₀ m) := by
  let J := I^m
  let s₀ := actualPowerIdealGeneratorSection I U₀ g₀ hg₀ m
  let s₁ := actualPowerIdealGeneratorSection I U₁ g₁ hg₁ m
  let u₀ : Γ(X,U₀.val) →+* Γ(X,V) := (X.presheaf.map (homOfLE h₀).op).hom
  let u₁ : Γ(X,U₁.val) →+* Γ(X,V) := (X.presheaf.map (homOfLE h₁).op).hom
  let t₀ := J.sheaf.presheaf.map (homOfLE h₀).op s₀
  let t₁ := J.sheaf.presheaf.map (homOfLE h₁).op s₁
  have hS (U : X.affineOpens) (g : Γ(X,U.val)) (hg : I.ideal U = Ideal.span (Set.singleton g))
      (h : V ≤ U.val) :
      J.sheafι.app V (J.sheaf.presheaf.map (homOfLE h).op (actualPowerIdealGeneratorSection I U g hg m)) =
        X.presheaf.map (homOfLE h).op (g^m) := by
    let s := actualPowerIdealGeneratorSection I U g hg m
    have hₓ : J.sheafι.app U.val s = g^m := J.sheafι_app_sectionMk _ _
    exact (J.sheafι_app_map (homOfLE h) s).trans
      (congrArg (X.presheaf.map (homOfLE h).op).hom hₓ)
  have hL : u₁ (g₁^m) = r^m * u₀ (g₀^m) := by
    exact (map_pow u₁ g₁ m).trans
      ((congrArg (fun z : Γ(X,V) => z^m) hr).trans
        ((mul_pow r (u₀ g₀) m).trans
          (congrArg (fun z : Γ(X,V) => r^m*z) (map_pow u₀ g₀ m).symm)))
  let read (z : Γ(J.sheaf,V)) : Γ(X,V) :=
    Scheme.Modules.Hom.app (X := X) J.sheafι V z
  have hR : read (r^m • t₀) = r^m * read t₀ :=
    Scheme.Modules.Hom.app_smul J.sheafι (r^m) t₀
  apply J.sheafι_app_injective V
  exact (hS U₁ g₁ hg₁ h₁).trans (hL.trans
    ((congrArg (fun z : Γ(X,V) => r^m*z) (hS U₀ g₀ hg₀ h₀)).symm.trans hR.symm))

end EPI.ActualIdealPowerNativeTransition
