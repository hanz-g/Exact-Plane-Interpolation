import BiranIIBands

/-! All rational functions on the plane regular away from the
specified points extend; the proof uses their actual stalks. -/
namespace BiranII
open LinearMap
noncomputable section
universe u
variable {K : Type u} [Field K] [Uncountable K] [IsAlgClosed K]
  {L ι : Type*} [Fintype ι] [Field L] [Algebra K L] [Algebra (planeRing K) L]
  [IsFractionRing (planeRing K) L] [IsScalarTower K (planeRing K) L]
  (q : ι → K × K)

def regularOutside (z : L) : Prop :=
  ∀ p : K × K, p ∉ Set.range q → stalkOrder (affineEvaluation p) 0 z

omit [Algebra K L] [IsScalarTower K (planeRing K) L] [IsFractionRing (planeRing K) L]
    [Fintype ι] in
theorem clear_outside {z : L} (h : regularOutside q z) {d : planeRing K}
    (hd : ∀ i, affineEvaluation (q i) d = 0) :
    ∃ r : ℕ, ∃ a : planeRing K,
      z * (algebraMap (planeRing K) L d)^r = algebraMap (planeRing K) L a := by
  let _ := plane_finite_type K
  apply clear_regular (K := K)
  intro v hv
  obtain ⟨p,rfl⟩ := point_pair v
  apply h
  rintro ⟨i,rfl⟩
  exact hv (hd i)

theorem hartogs_plane (z : L) : regularOutside q z ↔ z ∈ range (toPlaneField K L) := by
  constructor
  · intro h
    let sx := Finset.univ.toList.map fun i => (q i).1
    let sy := Finset.univ.toList.map fun i => (q i).2
    obtain ⟨r,a,ha⟩ := clear_outside q h (d := yBands sy) (fun i =>
      band_zero yMinus _ sy (List.mem_map.mpr ⟨i,by simp,rfl⟩) (sub_self _))
    obtain ⟨s,b,hb⟩ := clear_outside q h (d := xBands sx) (fun i =>
      band_zero xMinus _ sx (List.mem_map.mpr ⟨i,by simp,rfl⟩) (sub_self _))
    obtain ⟨l,hl⟩ := band_powers yMinus sy r
    obtain ⟨t,ht⟩ := band_powers xMinus sx s
    rw [← map_pow,show yBands sy ^ r = yBands l from hl] at ha
    rw [← map_pow,show xBands sx ^ s = xBands t from ht] at hb
    obtain ⟨c,hc⟩ := grid_extension (z := z) (u := yBands l) (v := xBands t)
      (a := a) (b := b) ⟨⟨l,y_bands l⟩,x_bands t,ha,hb⟩
    exact ⟨⟨c.val,c.property⟩,hc⟩
  rintro ⟨f,rfl⟩ p _
  exact stalk_regular _ (show toRing K f ∈ atPoint (affineEvaluation p)^0 by simp)

end
end BiranII
