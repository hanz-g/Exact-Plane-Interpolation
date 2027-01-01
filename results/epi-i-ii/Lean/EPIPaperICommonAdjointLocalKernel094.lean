import EPIPaperICommonAdjointLineFactor094
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat

/-! II 10.2 and 10.4. The determinant kernel is free of rank one even at a zero of the column. -/

namespace EPI.Incidence.Adjoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open EPI.Incidence.SurfaceTrace
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open Scheme.IdealSheafData TopologicalSpace
open EPI.ExtRow
open MonoidalClosed EPI.Incidence.PlaneMotion
open EPI.Incidence.NormalDirections.Tangent

section
/-! Paper II, Lemmas 10.2 and 10.4. A colon of two principal ideals in a factorial domain is principal. -/
variable {R V N : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]

theorem principal_colon (a b : R) (n : a ≠ 0) :
    ∃ d : R, d ≠ 0 ∧ ∀ t, a ∣ t*b ↔ d ∣ t := by
  obtain ⟨d,c,g,h,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors a n b
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp n
  refine ⟨d,v,fun t => ?_⟩
  rw [mul_left_comm t,mul_dvd_mul_iff_left u]
  exact ⟨h.dvd_of_dvd_mul_right,fun e => dvd_mul_of_dvd_left e _⟩

omit [UniqueFactorizationMonoid R] in
theorem principal_image (f : N →ₗ[R] R) (inj : Function.Injective f) (d : R)
    (n : d ≠ 0) (h : ∀ t, (∃ x, f x = t) ↔ d ∣ t) :
    Nonempty (N ≃ₗ[R] R) := by
  obtain ⟨z,hz⟩ := (h d).mpr dvd_rfl
  let l : R →ₗ[R] N := LinearMap.id.smulRight z
  have e (r : R) : f (l r) = d * r := by
    change f (r • z) = _
    rw [_root_.map_smul,hz,smul_eq_mul,mul_comm]
  suffices Function.Bijective l from ⟨(LinearEquiv.ofBijective l this).symm⟩
  constructor
  · intro r s hrs
    exact mul_left_cancel₀ n ((e r).symm.trans ((congrArg f hrs).trans (e s)))
  · intro x
    obtain ⟨r,hr⟩ := (h _).mp ⟨x,rfl⟩
    exact ⟨r,inj ((e r).trans hr.symm)⟩
end

section
/-! Paper II, Lemmas 10.2 and 10.4. The kernel of the determinant is free of rank one over each factorial stalk. -/
variable {R V N : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
  (i : R →ₗ[R] V) (p : V →ₗ[R] R) (k : N →ₗ[R] V) (f : V →ₗ[R] R)
  (ep : Function.Exact i p) (ek : Function.Exact k f)
  (si : Function.Injective (f.comp i))

include ep ek si in
theorem free_kernel (sp : Function.Surjective p) (ik : Function.Injective k) :
    Nonempty (N ≃ₗ[R] R) := by
  let q := p.comp k
  have z (w : N) : f (k w) = 0 := (ek _).mpr ⟨w,rfl⟩
  have j : Function.Injective q := by
    refine (injective_iff_map_eq_zero q).mpr ?_
    intro w h
    obtain ⟨r,hr⟩ := (ep (k w)).mp h
    have e : r = 0 := si (by rw [LinearMap.comp_apply,hr,z,_root_.map_zero])
    exact ik (by rw [← hr,e,_root_.map_zero,_root_.map_zero])
  obtain ⟨y,hy⟩ := sp 1
  have n : f (i 1) ≠ 0 := fun h => one_ne_zero
    (si (h.trans (_root_.map_zero (f.comp i)).symm))
  obtain ⟨d,nd,hd⟩ := principal_colon (f (i 1)) (f y) n
  apply principal_image q j d nd
  intro t
  rw [← hd]
  constructor
  · rintro ⟨w,rfl⟩
    have u : p ((q w) • y - k w) = 0 := by
      rw [_root_.map_sub,_root_.map_smul,hy,smul_eq_mul,mul_one]
      exact sub_self _
    obtain ⟨r,hr⟩ := (ep _).mp u
    refine ⟨r,?_⟩
    have h := congrArg f hr
    rw [_root_.map_sub,_root_.map_smul,z,sub_zero,smul_eq_mul] at h
    rw [← h,mul_comm,← smul_eq_mul,← _root_.map_smul,← _root_.map_smul,smul_eq_mul,mul_one]
  · rintro ⟨r,hr⟩
    have h : f (t • y - r • i 1) = 0 := by
      rw [_root_.map_sub,_root_.map_smul,_root_.map_smul,smul_eq_mul,smul_eq_mul,hr,mul_comm,
        sub_self]
    obtain ⟨w,hw⟩ := (ek _).mp h
    refine ⟨w,?_⟩
    change p (k w) = _
    rw [hw,_root_.map_sub,_root_.map_smul,_root_.map_smul,hy,
      (ep (i 1)).mpr ⟨1,rfl⟩,smul_eq_mul,mul_one,smul_zero,sub_zero]
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Use arbitrary frames on the three lines. -/
variable {R V N : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
  {A B D : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup D] [Module R D]

theorem kernel_by_frames (i : A →ₗ[R] V) (p : V →ₗ[R] B) (k : N →ₗ[R] V) (f : V →ₗ[R] D)
    (a : R ≃ₗ[R] A) (b : R ≃ₗ[R] B) (c : R ≃ₗ[R] D)
    (ep : Function.Exact i p) (ek : Function.Exact k f)
    (inj : Function.Injective (f.comp i)) (sp : Function.Surjective p)
    (ik : Function.Injective k) : Nonempty (N ≃ₗ[R] R) := by
  apply free_kernel (i.comp a.toLinearMap) (b.symm.toLinearMap.comp p) k
    (c.symm.toLinearMap.comp f) _ _ _ (b.symm.surjective.comp sp) ik
  · intro v
    change b.symm (p v) = 0 ↔ ∃ r, i (a r) = v
    rw [map_eq_zero_iff b.symm b.symm.injective,ep v]
    exact ⟨fun ⟨w,e⟩ => ⟨a.symm w,by simpa using e⟩,fun ⟨r,e⟩ => ⟨a r,e⟩⟩
  · intro v
    change c.symm (f v) = 0 ↔ _
    rw [map_eq_zero_iff c.symm c.symm.injective]
    exact ek v
  · exact c.symm.injective.comp (inj.comp a.injective)
end

section
/-! Paper II, Lemmas 10.2 and 10.4. A nonzero first coefficient makes every stalk of the kernel free of rank one. -/
variable [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (S T D : InvertibleSheaf X) (F : ExtRow S.obj T.obj) (f : F.E ⟶ D.obj)

theorem kernel_stalk [Mono (F.i ≫ f)] (x : X) :
    Nonempty ((kernel f).presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x) := by
  have e := ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (kernel.ι f) f (kernel.condition f)) (kernelIsKernel f)
  have i := (F.i ≫ f).stalkₗ_injective_of_mono x
  rw [Hom.stalkₗ_comp] at i
  exact kernel_by_frames (F.i.stalkₗ x) (F.p.stalkₗ x) ((kernel.ι f).stalkₗ x) (f.stalkₗ x)
    (nonempty_linearEquiv_stalk_of_isInvertible S.obj x).some
    (nonempty_linearEquiv_stalk_of_isInvertible T.obj x).some
    (nonempty_linearEquiv_stalk_of_isInvertible D.obj x).some
    (exact_stalkₗ_of_exact F.short.exact x) (exact_stalkₗ_of_exact e x)
    i (F.p.stalkₗ_surjective_of_epi x) ((kernel.ι f).stalkₗ_injective_of_mono x)
end

end
end EPI.Incidence.Adjoint
