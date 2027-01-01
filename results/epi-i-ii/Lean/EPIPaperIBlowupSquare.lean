import EPIPaperIBlowupCut

/-! A commuting square on the actual blow-up charts. The map between the two standard charts is unique over the plane. -/
namespace EPI.Incidence.Coble.ModifiedChart
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open Polynomial
variable {K : Type*} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type*} [CommRing A] [CommRing B] {x y : A}

theorem restriction_unique (S : Expansion K m) (i : Face) :
    OverMap (surfacePull S i) (curvePull S i) := by
  obtain ⟨a,b,_⟩ := on_hyp (on_curve_centre S i)
  exact native_pair (turn S i) a b

def restrictCurve (S : Expansion K m) (i : Face) : SurfaceChart S i →+* CurveChart S i :=
  (restriction_unique S i).exists.choose

theorem restricts (S : Expansion K m) (i : Face) (x) :
    restrictCurve S i (surfacePull S i x) = curvePull S i x :=
  DFunLike.congr_fun (restriction_unique S i).exists.choose_spec x

structure Square (S : Expansion K m) (i : Face) where
  ambient : Surface i S ≃+* SurfaceChart S i
  strict : Curve S i ≃+* CurveChart S i
  ambient_map : ∀ b, ambient (onSurface S i b) = surfacePull S i b
  strict_map : ∀ b, strict (over S i b) = curvePull S i b
  compatible : ∀ b, restrictCurve S i (ambient b) = strict (cut S i b)

theorem square (a : Entire S) (i : Face) : Nonempty (Square S i) := by
  obtain ⟨E,h⟩ := ambient_native a.base i
  obtain ⟨F,q⟩ := curve_native a i
  refine ⟨⟨E,F,h,q,?_⟩⟩
  let u := (restrictCurve S i).comp E.toRingHom
  let w := F.toRingHom.comp (cut S i)
  obtain ⟨r,t,_⟩ := on_hyp (on_curve_centre S i)
  have k : u = w := by
    apply ExistsUnique.unique (surface_regular r t)
    · exact RingHom.ext fun x => (congrArg (restrictCurve S i) (h x)).trans (restricts _ _ _)
    exact RingHom.ext q
  exact fun x => DFunLike.congr_fun k x

end
end EPI.Incidence.Coble.ModifiedChart
