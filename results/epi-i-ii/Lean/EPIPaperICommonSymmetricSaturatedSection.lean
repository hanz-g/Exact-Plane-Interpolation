import EPIPaperICommonSymmetricNegativeSubline
import EPINativeSectionResidueAdaptedBasis

/-! Every nowhere zero section of a rank two bundle gives a line quotient -/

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
open AffineParameters
variable {A : X.Modules} (D : EPI.ExtRow A T) (b : V ⟶ T)
open Lift (first)
variable {L : X.Modules} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open Hartogs Filter
attribute [local instance] openAlgebra globalSectionsBaseModule
attribute [local instance 2100] Field.toCommRing
variable {σ : Type} (v : σ → (V ⟶ T)) (a : σ → K)
open TauCeti.AlgebraicGeometry
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable (I : X.IdealSheafData)
open Module
attribute [local instance] Presented.split_qc Presented.pull_qc
open TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] cohomologyBaseModule
open EPI.ActualNormalConnecting Branch
variable (K)
variable {B N M : InvertibleSheaf X}
open LineExtension Scheme.IdealSheafData IsLocalRing EPI.NativeMatchedPoleFirstOrder
open EPI.Incidence.Coble.CurveEuler
variable {J : X.IdealSheafData}
open EPI.NativeSectionDeterminant
variable (G : FiniteLocallyFreeSheaf.FixedRank X 2)

section
/-! Use the residue-adapted bases on a cofinal family of affine opens -/
namespace Presented

def localFirst (s : Γ(V,⊤)) (U : X.Opens) : Prop :=
  IsAffineOpen U ∧ ∃ b : Module.Basis (Fin 2) Γ(X,U) Γ(V,U),
    b 0 = V.presheaf.map U.leTop.op s

theorem first_is_basis (s : Γ(G.obj.obj,⊤)) (h : zeroFree G.obj.obj s) :
    Opens.IsBasis (Set.range (fun c : {U : X.Opens // localFirst s U} => c.val)) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro W x hx
  obtain ⟨U,i,u,j,b,m⟩ :=
    actual_native_section_residue_adapted_affine_basis G s x W hx (h x)
  exact ⟨U,⟨⟨U,i,b,m⟩,rfl⟩,u,j⟩

theorem arrow_value (s : Γ(V,⊤)) (U : X.Opens) (t : Γ(X,U)) :
    (arrowOf V s).app U t = t • V.presheaf.map U.leTop.op s := by
  let f := arrowOf V s
  have j := f.app_smul t (unitFrame U).section₀
  have w : t • (unitFrame U).section₀ = t := mul_one t
  rw [w] at j
  have r : f.app U (unitFrame U).section₀ = V.presheaf.map U.leTop.op s := by
    have q := f.naturality_apply U.leTop (1 : Γ(X,⊤))
    rw [value_arrow] at q
    have m : (𝟙_ X.Modules).presheaf.map U.leTop.op (1 : Γ(X,⊤)) = (unitFrame U).section₀ :=
      map_one (X.presheaf.map U.leTop.op).hom
    exact (congrArg (f.app U) m.symm).trans q
  exact j.trans (congrArg (t • ·) r)
end Presented
end

section
/-! A nowhere zero section is a monomorphism of sheaves -/
namespace Presented

theorem arrow_mono (s : Γ(G.obj.obj,⊤)) (h : zeroFree G.obj.obj s) :
    Mono (arrowOf G.obj.obj s) := by
  constructor
  intro Z f j l
  apply TauCeti.SheafOfModules.hom_ext_of_isBasis (first_is_basis G s h)
  intro c x
  obtain ⟨b,t⟩ := c.property.2
  have a := ConcreteCategory.congr_hom
    (congrArg (fun y : Z ⟶ G.obj.obj => y.app c.val) l) x
  change (arrowOf _ s).app c.val (f.app c.val x) = (arrowOf _ s).app c.val (j.app c.val x) at a
  erw [arrow_value,arrow_value,← t] at a
  have e := congrArg (fun z => b.repr z 0) a
  erw [b.repr.map_smul,b.repr.map_smul,b.repr_self,Finsupp.smul_apply,Finsupp.smul_apply,
    Finsupp.single_eq_same,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at e
  exact e
end Presented
end

section
/-! The image of the second basis vector freely generates the quotient -/
namespace Presented

theorem quotient_basis {A H D : Type u} [CommRing A]
    [AddCommGroup H] [AddCommGroup D] [Module A H] [Module A D]
    (b : Module.Basis (Fin 2) A H) (q : H →ₗ[A] D)
    (f : Function.Surjective q)
    (t : ∀ v, q v = 0 ↔ ∃ r : A, r • b 0 = v) :
    Function.Bijective (fun r : A => r • q (b 1)) := by
  have z : q (b 0) = 0 := (t _).mpr ⟨1,one_smul _ _⟩
  constructor
  · intro a c h
    change a • q (b 1) = c • q (b 1) at h
    have e : q ((a-c) • b 1) = 0 := by rw [q.map_smul,sub_smul,h,sub_self]
    obtain ⟨v,w⟩ := (t _).mp e
    have i := congrArg (fun y => b.repr y 1) w
    simp only [b.repr.map_smul,b.repr_self,Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),Finsupp.single_eq_same,
      smul_eq_mul,mul_zero,mul_one] at i
    exact sub_eq_zero.mp i.symm
  · intro x
    obtain ⟨v,rfl⟩ := f x
    refine ⟨b.repr v 1,?_⟩
    have i := congrArg q (b.sum_repr v)
    rw [Fin.sum_univ_two,map_add,q.map_smul,q.map_smul,z,smul_zero,zero_add] at i
    exact i
end Presented
end

section
/-! Affineness and the second vector give a finite projective module on each chart -/
namespace Presented

variable [W.IsQuasicoherent]

theorem free_quotient {s : Γ(V,⊤)} {p : V ⟶ W} {z : arrowOf V s ≫ p = 0}
    (a : (ShortComplex.mk _ _ z).ShortExact) (h : localFirst s U) :
    Nonempty (Γ(X,U) ≃ₗ[Γ(X,U)] Γ(W,U)) := by
  obtain ⟨i,b,t⟩ := h
  have k := shortExact_map_sectionsFunctor a i
  let f : Γ(V,U) →ₗ[Γ(X,U)] Γ(W,U) := ((sectionsFunctor U).map p).hom
  let l : Γ(X,U) →ₗ[Γ(X,U)] Γ(W,U) :=
    (LinearMap.id : Γ(X,U) →ₗ[Γ(X,U)] Γ(X,U)).smulRight (f (b 1))
  have e : Function.Bijective l := by
    apply quotient_basis b f k.moduleCat_surjective_g
    intro v
    have w := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp k.exact v
    change f v = 0 ↔ ∃ r : Γ(X,U), (arrowOf V s).app U r = v at w
    simp_rw [arrow_value,← t] at w
    exact w
  exact ⟨LinearEquiv.ofBijective l e⟩
end Presented
end

section
/-! A cokernel locally free on the cofinal adapted charts is finite locally free -/
namespace Presented

theorem finite_quotient (s : Γ(G.obj.obj,⊤)) (h : zeroFree G.obj.obj s)
    {p : G.obj.obj ⟶ W} {z : arrowOf G.obj.obj s ≫ p = 0}
    (a : (ShortComplex.mk _ _ z).ShortExact) [W.IsQuasicoherent] :
    Scheme.Modules.isFiniteLocallyFree X W := by
  let J := {U : X.Opens // localFirst s U}
  let A : J → X.Opens := fun i => i.val
  have v : ⨆ i, A i = ⊤ := by
    apply top_unique
    intro x hx
    obtain ⟨U,⟨i,rfl⟩,u,_⟩ := Opens.isBasis_iff_nbhd.mp (first_is_basis G s h) hx
    exact Opens.mem_iSup.mpr ⟨i,u⟩
  apply W.isFiniteLocallyFree_of_finite_projective_sections A (fun i => i.property.1) v
  intro i
  obtain ⟨e⟩ := free_quotient a i.property
  exact ⟨Module.Finite.equiv e,Module.Projective.of_equiv e⟩
end Presented
end

section
/-! Every nowhere vanishing section of a rank two vector bundle has line bundle quotient -/
namespace Presented

theorem line_quotient (s : Γ(G.obj.obj,⊤)) (h : zeroFree G.obj.obj s)
    {p : G.obj.obj ⟶ W} {z : arrowOf G.obj.obj s ≫ p = 0}
    (a : (ShortComplex.mk _ _ z).ShortExact) [W.IsQuasicoherent] :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X W := by
  let L : FiniteLocallyFreeSheaf X := ⟨W,finite_quotient G s h a⟩
  let O : InvertibleSheaf X := ⟨𝟙_ X.Modules,inferInstance⟩
  let F := (InvertibleSheaf.toFiniteLocallyFree X).obj O
  apply (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one L).mpr
  intro x
  have t := FiniteLocallyFreeSheaf.rank_apply_of_shortExact (E:=F) (F:=G.obj) (G:=L) a x
  have u : F.rank x = 1 := InvertibleSheaf.rank_toFiniteLocallyFree_apply O x
  rw [G.rank_apply,u] at t
  omega

theorem saturated : saturatedSections G.obj.obj := by
  intro s h
  let j := arrowOf G.obj.obj s
  have _ : Mono j := arrow_mono G s h
  let _ : (cokernel j).IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel _
  have w : (ShortComplex.mk j (cokernel.π j) (cokernel.condition j)).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel j))
      inferInstance inferInstance
  exact ⟨⟨_,line_quotient G s h w⟩,_,_,w⟩
end Presented
end

section
/-! Automatic saturation for all extensions of lines and all their invertible twists -/
namespace Presented

variable (R : EPI.ExtRow B.obj N.obj)

theorem rank_two :
    ∃ G : FiniteLocallyFreeSheaf.FixedRank X 2, G.obj.obj = R.E := by
  let U := (InvertibleSheaf.toFixedRankOne X).obj B
  let W := (InvertibleSheaf.toFixedRankOne X).obj N
  exact ⟨FiniteLocallyFreeSheaf.FixedRank.ofShortExact (E:=U) (G:=W) R.short,
    FiniteLocallyFreeSheaf.FixedRank.ofShortExact_obj_obj (E:=U) (G:=W) R.short⟩

theorem saturated_row : saturatedSections R.E := by
  obtain ⟨E,t⟩ := rank_two (B:=B) (N:=N) R
  rw [← t]
  exact saturated E

theorem saturated_twist (L : InvertibleSheaf X) : saturatedSections (R.E ⊗ L.obj) := by
  obtain ⟨E,t⟩ := rank_two (B:=B) (N:=N) R
  rw [← t,← FiniteLocallyFreeSheaf.FixedRank.twist_obj_obj E L]
  exact saturated _
end Presented
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
