import EPIActualStrictHigher
import EPISharedNativeOriginalSignedPlaneHigherZero

/-! Strict plane blow-ups are acyclic for the structure sheaf.
The proof also treats arbitrary nonnegative weighted systems in
degrees ≥ 2. No rationality theorem is an input. -/
namespace EPI.ActualNormalConnecting
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection EPI.ActualNativeFrameTransport
open EPIShared.NativeOriginalSignedPlaneHigherZero EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {X : Scheme.{u}} {ι : Type} [Fintype ι]
    {p : ι → k × k} {u : X ⟶ Plane k}

abbrev unitLine (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def Acyclic (X : Scheme.{u}) : Prop := ∀ n : ℕ, Subsingleton (Cohomology (unitLine X) (n+1))

theorem twist_frames (k : Type u) [Field k] (D : ℕ) : HasNativeCofinalFrames (twist k D) := by
  let P := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
  have hxs (j : Option (Fin 2)) : MvPolynomial.X j ∈ P 1 := MvPolynomial.X_mem_homogeneousSubmodule j
  have hcov : (⨆ j, Proj.basicOpen P (MvPolynomial.X j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top P MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  exact pullback_hasNativeCofinalFrames (𝟙 (Plane k)) _
    (proj_hasNativeCofinalFrames MvPolynomial.X hxs hcov (D : ℤ))

theorem Higher.plane (r : Higher (marks p) u) (D : ℕ) (n : ι → ℕ) :
    HasNativeCofinalFrames (weighted (marks p) (twist k D) n u) ∧
    ∀ q : ℕ, Subsingleton (Cohomology (weighted (marks p) (twist k D) n u) (q+2)) := by
  obtain ⟨h,t⟩ := r.2 (twist k D) (twist_frames k D) n
  refine ⟨h,fun q => (t q).mpr ?_⟩
  let e := (Scheme.Modules.pullbackId (Plane k)).app
    (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))
  exact (Scheme.Modules.subsingleton_cohomology_congr e (q+2)).mpr
    (actual_original_option_plane_positive_higher_zero k D q)

def zero_iso (p : ι → k × k) (u : X ⟶ Plane k) :
    weighted (marks p) (twist k 0) (fun _ => 0) u ≅ unitLine X := by
  let P := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
  let e : twist k 0 ≅ unitLine (Plane k) :=
    (Scheme.Modules.pullbackId (Plane k)).app (Proj.twistingSheaf P 0) ≪≫
      (Proj.unitIsoTwistingSheafZero P).symm
  let I := (∏ i, (marks p i).ker ^ (0:ℕ)).comap u
  have t : I = ⊤ := by
    simp only [I,pow_zero,Finset.prod_const_one]
    rw [Scheme.IdealSheafData.one_eq_top,Scheme.IdealSheafData.comap_top]
  let b : I.sheaf ≅ unitLine X :=
    eqToIso (congrArg Scheme.IdealSheafData.sheaf t) ≪≫ asIso (⊤ : X.IdealSheafData).sheafι
  let L := (pullback u).obj (twist k 0)
  exact TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := L) b ≪≫
    TauCeti.SheafOfModules.tensorProductUnitIsoRight X.sheaf L ≪≫
    (pullback u).mapIso e ≪≫ pullbackUnitIso u

theorem acyclic (s : both (ground k) (marks p) p (twist k) u)
    (r : Higher (marks p) u) : Acyclic X := by
  let _ : (Plane k).Over (Spec (CommRingCat.of k)) := ⟨ground k⟩
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨u ≫ ground k⟩
  intro n
  apply (Scheme.Modules.subsingleton_cohomology_congr (zero_iso p u) (n+1)).mp
  cases n with
  | succ q => exact (r.plane 0 (fun _ => 0)).2 q
  | zero =>
    obtain ⟨⟨e⟩,b,_⟩ := (s 0 (fun _ => 0)).2.2
    have h : Subsingleton (BiranII.Targets k (fun _ : ι => 0)) := by
      exact ⟨fun a b => funext fun i => funext fun j => Fin.elim0 j⟩
    exact ⟨fun x y => (e.trans b).injective (Subsingleton.elim _ _)⟩

end
end EPI.ActualNormalConnecting
