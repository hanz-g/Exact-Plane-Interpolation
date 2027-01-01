import EPIPaperICommonApplicationFirstMotionCriterion

/-! A frame of O(Q) whose canonical section reads exactly as the prescribed uniformizer -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
variable (τ : AtTrace (K:=K) J K) (h : τ.g (closedPoint (PowerSeries K)) ∈ U)
attribute [local instance] openAlgebra

section
/-! Shrinking a coordinate with nonzero residue at the specified formal branch -/
include h in
theorem on_basic_of_residue (x : Γ(X,U)) (n : PowerSeries.constantCoeff (τ.read h x) ≠ 0) :
    τ.g (closedPoint (PowerSeries K)) ∈ X.basicOpen x := by
  have b := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr n)
  let e := Scheme.ΓSpecIso (.of (PowerSeries K))
  have u : IsUnit (τ.g.appLE U ⊤ (τ.full h) x) := by
    have k := b.map e.inv.hom
    exact (congrArg IsUnit (ConcreteCategory.congr_hom e.hom_inv_id _)).mp k
  have a := Scheme.basicOpen_appLE τ.g ⊤ U (τ.full h) x
  rw [Scheme.basicOpen_of_isUnit _ u,top_inf_eq] at a
  change closedPoint (PowerSeries K) ∈ τ.g ⁻¹ᵁ X.basicOpen x
  rw [← a]
  trivial

include h in
theorem vanishing_test [QuasiSeparatedSpace X] [IsSeparated (X ↘ Spec (.of K))]
    (P : RationalSection K J) (a : IsAffineOpen U) (x : Γ(X,U)) :
    x ∈ J.sections U ↔ PowerSeries.constantCoeff (τ.read h x) = 0 := by
  have p := τ.support P h
  rw [τ.residue_value P h p a]
  change x ∈ J.sections (⟨U,a⟩ : X.affineOpens).1 ↔ _
  rw [J.sections_eq_ideal,P.kernel p a,RingHom.mem_ker]
  rfl
end

section
/-! A parameter with Taylor series X generates the actual marking ideal after shrinking -/
def LineFrame.rescaled (e : LineFrame T U) {a : Γ(X,U)} (b : IsUnit a) :
    LineFrame T U where
  section₀ := a • e.section₀
  frame := by
    intro D i
    simp only [Scheme.Modules.map_smul,← mul_smul]
    have c := b.map (baseMap i)
    refine (e.frame D i).comp (f:=fun r => r * baseMap i a) ?_
    obtain ⟨d,y⟩ := c.exists_left_inv
    have k (r : Γ(X,D)) : r * d * baseMap i a = r := by rw [mul_assoc,y,mul_one]
    exact ⟨fun x y t => c.mul_right_cancel t,fun r => ⟨r*d,k r⟩⟩

variable [QuasiSeparatedSpace X] [IsSeparated (X ↘ Spec (.of K))]
include h in
theorem local_generator (P : RationalSection K J) (g : IsAffineOpen U)
    (e : LineFrame J.sheaf U) (u : Γ(X,U)) (w : τ.read h u = PowerSeries.X) :
    ∃ a : Γ(X,U), PowerSeries.constantCoeff (τ.read h a) ≠ 0 ∧
      a * (show Γ(X,U) from J.sheafι.app U e.section₀) = u := by
  have hu : u ∈ J.sections U := (vanishing_test τ h P g u).mpr (by rw [w,PowerSeries.constantCoeff_X])
  obtain ⟨a,h₁⟩ := e.at_self.surjective (J.sectionMk u hu)
  let s : Γ(X,U) := J.sheafι.app U e.section₀
  have z : a * s = u := (J.sheafι.app_smul _ _).symm.trans
    ((congrArg (J.sheafι.app U) h₁).trans (J.sheafι_app_sectionMk u hu))
  refine ⟨a,?_,z⟩
  have l := (vanishing_test τ h P g s).mp (J.sheafι_app_mem U e.section₀)
  obtain ⟨r,v⟩ := PowerSeries.X_dvd_iff.mpr l
  have t : τ.read h a * r = 1 := by
    apply mul_left_cancel₀ PowerSeries.X_ne_zero
    rw [mul_left_comm,← v,← map_mul,z,w,mul_one]
  exact isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp
    ⟨⟨_,r,t,(mul_comm _ _).trans t⟩,rfl⟩)
end

section
/-! A pointed affine trivialization whose included generator has the prescribed Taylor series -/
variable [QuasiSeparatedSpace X] [IsSeparated (X ↘ Spec (.of K))]
include h in
theorem parameter_frame (P : RationalSection K J) (d : J.IsEffectiveCartier)
    (a : τ.HasParameter) :
    ∃ (D : X.Opens) (_ : IsAffineOpen D) (p : τ.g (closedPoint (PowerSeries K)) ∈ D)
      (_ : D ≤ U) (e : LineFrame J.sheaf D),
      τ.read p (J.sheafι.app D e.section₀) = PowerSeries.X := by
  obtain ⟨W,r,u,w⟩ := a
  obtain ⟨G,g,l,b,⟨f⟩⟩ := line_affine d.toInvertibleSheaf
    (show τ.g (closedPoint (PowerSeries K)) ∈ W ⊓ U from ⟨r,h⟩)
  let e : LineFrame J.sheaf G := f.via (eqToIso d.toInvertibleSheaf_obj)
  let i := homOfLE (b.trans inf_le_left)
  let v := baseMap i u
  have k : τ.read l v = PowerSeries.X := (τ.shrink l (b.trans inf_le_left) r _).trans w
  obtain ⟨x,t,z⟩ := local_generator τ l P g e v k
  let D := X.basicOpen x
  let j : D ⟶ G := homOfLE (X.basicOpen_le x)
  have p := on_basic_of_residue τ l x t
  have s : IsUnit (baseMap j x) := X.toRingedSpace.isUnit_res_basicOpen x
  let e' := (e.restrict j).rescaled s
  refine ⟨D,g.basicOpen x,p,(X.basicOpen_le x).trans (b.trans inf_le_right),e',?_⟩
  have a₀ : J.sheafι.app D e'.section₀ = baseMap j v := by
    change J.sheafι.app D (baseMap j x • J.sheaf.presheaf.map j.op e.section₀) = _
    rw [J.sheafι.app_smul,J.sheafι_app_map,← z,map_mul]
    rfl
  rw [a₀]
  exact (τ.shrink p (X.basicOpen_le x) l _).trans k
end

section
/-! The canonical map O to O(Q) in a frame dual to an actual parameter -/
variable (d : J.IsEffectiveCartier)

def poleDuality : (withPole d).obj ⊗ J.sheaf ≅ 𝟙_ X.Modules :=
  whiskerLeftIso _ (eqToIso d.toInvertibleSheaf_obj.symm) ≪≫
    (β_ _ d.toInvertibleSheaf.obj) ≪≫ d.toInvertibleSheaf.evaluationDualIso

def canonicalPole : 𝟙_ X.Modules ⟶ (withPole d).obj :=
  (poleDuality d).inv ≫ Hartogs.includeIdeal _ J

theorem pole_dual_frame (e : LineFrame J.sheaf U) :
    ∃ p : LineFrame (withPole d).obj U, (canonicalPole d).app U (1 : Γ(X,U)) =
      (show Γ(X,U) from J.sheafι.app U e.section₀) • p.section₀ := by
  let t := (unitFrame U).via (poleDuality d).symm
  obtain ⟨x,hx⟩ := (twistFrame (withPole d).obj e).surjective t.section₀
  let p := e.untwist t x hx
  exact ⟨p,(congrArg ((Hartogs.includeIdeal (withPole d).obj J).app U) hx.symm).trans
    (Lift.included p e)⟩

include h in
theorem canonical_pole_chart [QuasiSeparatedSpace X] [IsSeparated (X ↘ Spec (.of K))]
    (P : RationalSection K J) (a : τ.HasParameter) :
    ∃ (D : X.Opens) (_ : IsAffineOpen D) (l : τ.g (closedPoint (PowerSeries K)) ∈ D)
      (_ : D ≤ U) (p : LineFrame (withPole d).obj D) (u : Γ(X,D)),
      τ.read l u = PowerSeries.X ∧ (canonicalPole d).app D (1 : Γ(X,D)) = u • p.section₀ := by
  obtain ⟨D,g,l,b,e,w⟩ := parameter_frame τ h P d a
  obtain ⟨p,t⟩ := pole_dual_frame d e
  exact ⟨D,g,l,b,p,_,w,t⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
