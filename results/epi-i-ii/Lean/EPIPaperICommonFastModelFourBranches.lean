import EPIPaperICommonFastModelEqualizer

/-! I, §7.1. The contraction has no other points over the two nodes and is unchanged off them. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}
open TauCeti (tensorPow)
open CategoryTheory.Functor MonoidalCategory
variable (j : Y ⟶ X) {M N : X.Modules} {L : InvertibleSheaf X}

section
/-! I, §7.1. The finite map of the central line is an isomorphism away from the two nodes. -/
variable {R : Scheme.{u}} {f : X ⟶ Z} {π : X ⟶ S} {ρ : R ⟶ S}
namespace Paired
variable (d : Paired f π ρ) [IsContraction f] [Subsingleton S] [IsSeparated ρ] [IsFinite d.ν]

theorem off_app (x : S) {V : Z.Opens}
    (a : d.ν (d.ends 0 x) ∉ V) (b : d.ν (d.ends 2 x) ∉ V) : IsIso (d.ν.app V) := by
  have := d.dominant
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨d.ν.app_injective _,fun s => ?_⟩
  exact ((d.equalizer s).mpr ⟨fun u _ => False.elim (a (u trivial)),
    fun u _ => False.elim (b (u trivial))⟩).exists

theorem off_iso (x : S) {V : Z.Opens}
    (a : d.ν (d.ends 0 x) ∉ V) (b : d.ν (d.ends 2 x) ∉ V) : IsIso (d.ν ∣_ V) := by
  apply (isContraction_iff_isIso _).mp
  constructor
  intro U
  have v : V.ι ''ᵁ U ≤ V := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  rw [morphismRestrict_app]
  refine IsIso.comp_isIso' (d.off_app x (V:=V.ι ''ᵁ U) (fun h => a (v h))
    (fun h => b (v h))) ?_
  apply Functor.map_isIso

end Paired
end

section
/-! I, §7.1. A function vanishing at the four ends descends, so no other point lies over either node. -/
variable {R : Scheme.{u}} {f : X ⟶ Z} {π : X ⟶ S} {ρ : R ⟶ S}
namespace Paired
variable (d : Paired f π ρ) [IsContraction f] [Subsingleton S] [IsSeparated ρ] [IsFinite d.ν]

omit [Subsingleton S] [IsFinite d.ν] in
theorem extend_zero (V : Z.Opens) (s : Γ(R,d.ν ⁻¹ᵁ V))
    (a : ∀ i, (d.ends i).app _ s = 0) :
    ∃ t : Γ(Z,V), d.ν.app V t = s ∧ ∀ i, (d.ends i ≫ d.ν).app V t = 0 := by
  obtain ⟨t,u,-,-⟩ := d.descend V s 0 0 (by rw [map_zero];constructor <;> erw [a,map_zero])
    (by rw [map_zero];constructor <;> erw [a,map_zero])
  refine ⟨t,u,fun i => ?_⟩
  change (d.ends i).app _ (d.ν.app V t) = 0
  rw [u,a]

omit [Subsingleton S] in
theorem on_trace {V : Z.Opens} (hV : IsAffineOpen V) {y : R} (v : d.ν y ∈ V)
    {x : S} {j : Fin 4} (h : d.ν y = d.ν (d.ends j x)) :
    y ∈ (⨅ i, (d.ends i).ker).support := by
  let W : R.affineOpens := ⟨_,hV.preimage d.ν⟩
  have m (t : Fin 4) : IsClosedImmersion (d.ends t) :=
    (d.ends t).isClosedImmersion_of_comp_eq_id (d.rational t)
  rw [mem_support_iff_of_mem (U:=W) (show y ∈ W.val from v),Scheme.mem_zeroLocus_iff]
  intro s hs hy
  have z (i) : (d.ends i).app W.val s = 0 := by
    have w : s ∈ (d.ends i).ker.ideal W :=
      (show (⨅ j, (d.ends j).ker) ≤ (d.ends i).ker from iInf_le _ i) W hs
    rw [Scheme.Hom.ker_apply,RingHom.mem_ker] at w
    exact w
  obtain ⟨t,a,b⟩ := d.extend_zero V s z
  rw [← a,← d.ν.preimage_basicOpen,d.ν.mem_preimage,h] at hy
  change x ∈ (d.ends j ≫ d.ν) ⁻¹ᵁ Z.basicOpen t at hy
  rw [Scheme.Hom.preimage_basicOpen,b,Scheme.basicOpen_zero] at hy
  exact hy

end Paired
end

section
/-! I, §7.1. The inverse image of the smooth open is the projective line with precisely the four labelled points removed. -/
variable {R : Scheme.{u}} {f : X ⟶ Z} {π : X ⟶ S} {ρ : R ⟶ S}
namespace Paired
variable (d : Paired f π ρ) [IsContraction f] [Subsingleton S] [IsSeparated ρ] [IsFinite d.ν]

theorem only_ends (x : S) {y : R} {i : Fin 4} (k : d.ν y = d.ν (d.ends i x)) :
    ∃ j, y = d.ends j x := by
  obtain ⟨U,h,t,_⟩ := exists_isAffineOpen_mem_and_subset
    (show d.ν y ∈ (⊤ : Z.Opens) from trivial)
  have m (j : Fin 4) : IsClosedImmersion (d.ends j) :=
    (d.ends j).isClosedImmersion_of_comp_eq_id (d.rational j)
  by_contra e
  apply avoids_all (fun j => (d.ends j).ker) (x:=y) _ (d.on_trace h t k)
  intro j v
  change y ∈ ((d.ends j).ker.support : Set R) at v
  rw [Scheme.Hom.support_ker,(d.ends j).isClosedEmbedding.isClosed_range.closure_eq] at v
  obtain ⟨u,rfl⟩ := v
  exact e ⟨j,by rw [Subsingleton.elim u x]⟩

omit [IsContraction f] [Subsingleton S] [IsSeparated ρ] [IsFinite d.ν] in
theorem ends_images (x : S) (i : Fin 4) :
    d.ν (d.ends i x) = d.ν (d.ends 0 x) ∨ d.ν (d.ends i x) = d.ν (d.ends 2 x) := by
  fin_cases i
  · exact .inl rfl
  · left
    change (d.ends 1 ≫ d.ν) x = (d.ends 0 ≫ d.ν) x
    exact congrArg (fun f : S ⟶ Z => f x) d.first.pair.symm
  · exact .inr rfl
  right
  exact congrArg (fun f : S ⟶ Z => f x) d.last.pair.symm

theorem complement (x : S) {U : Z.Opens}
    (e : ∀ z : Z, z ∈ U ↔ z ≠ d.ν (d.ends 0 x) ∧ z ≠ d.ν (d.ends 2 x)) (y : R) :
    y ∈ d.ν ⁻¹ᵁ U ↔ ∀ i, y ≠ d.ends i x := by
  rw [d.ν.mem_preimage,e]
  constructor
  · rintro ⟨a,b⟩ i rfl
    exact (d.ends_images x i).elim a b
  intro h
  have a (i) : d.ν y ≠ d.ν (d.ends i x) := fun b =>
    (d.only_ends x b).elim fun j l => h j l
  exact ⟨a 0,a 2⟩

end Paired
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
