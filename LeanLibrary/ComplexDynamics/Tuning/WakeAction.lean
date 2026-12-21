module

public import LeanLibrary.ComplexDynamics.Tuning.CenterAction

/-! Independence of all real representatives of the characteristic angles. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.WindowFrontier LeanLibrary.DynamicalRays LeanLibrary.ExternalApproximants
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.WindowPullback
open LeanLibrary.MilnorGeometry LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open LeanLibrary.CommonParameterTip LeanLibrary.CharacteristicGap LeanLibrary.ParabolicRoots
open LeanLibrary.SectorCoordinates LeanLibrary.ExteriorSector LeanLibrary.CanonicalRays
open LeanLibrary.ParabolicAccessPeriod LeanLibrary.ReturnLocus LeanLibrary.ClosedWake

variable {a b d e : ℝ} {w c z : ℂ} {m n : ℕ}

theorem common_shift (h : WakeData a b m w) (g : WakeData d e n w) :
    ∃ k : ℤ, a = d+k ∧ b = e+k := by
  obtain ⟨hl,hr⟩ := ordered_pair_unique h g
  obtain ⟨k,hk⟩ := equal_phase_period hl
  have ha := (root_portrait h).2.choose_spec
  have hd := (root_portrait g).2.choose_spec
  refine ⟨k,hk,?_⟩
  have ht : a < e+k := by linarith [hd.lower]
  have hu : e+k < a+1 := by linarith [hd.upper]
  have hp : direction b = direction (e+k) := by rwa [direction_periodic]
  rcases lt_trichotomy b (e+k) with hb|hb|hb
  · exact (arc_end_distinct hb (by linarith [ha.lower]) hp).elim
  · exact hb
  · exact (arc_end_distinct hb (by linarith [ha.upper]) hp.symm).elim

theorem same_wake (h : WakeData a b m w) (g : WakeData d e n w) :
    openWake a b w = openWake d e w := by
  obtain ⟨k,rfl,rfl⟩ := common_shift h g
  unfold openWake wakeBoundary levelLoop
  rw [show (d+k+(e+k))/2 = (d+e)/2+k by ring]
  simp only [direction_periodic]

theorem same_piece {x y : ℂ} {U V D L B W : Set ℂ}
    (h : WakeData a b m w) (g : WakeData d e m w)
    (M : Geometry c a b m (wakeMark a c) x U D V)
    (N : Geometry c d e m (wakeMark d c) y L B W) : U = L := by
  obtain ⟨k,rfl,rfl⟩ := common_shift h g
  let δ := (e-d)/(2:ℝ)^(m+1)
  have hd : 0 < δ := div_pos (sub_pos.mpr N.piece.gap.lower) (by positivity)
  let p := angularChart (seriesAt c) (d+δ/2,1)
  have hu : p ∈ U := by
    suffices p ∈ U ∩ outside c from this.1
    rw [M.piece.result.windows,show e+k-(d+k) = e-d by ring]
    refine Or.inl ⟨(d+δ/2+k,1),⟨⟨?_,?_⟩,one_pos⟩,?_⟩
    · change d+k < d+δ/2+k
      linarith
    · change d+δ/2+k < d+k+δ
      linarith
    · simp only [p,angularChart,direction_periodic]
  have hv : p ∈ L := by
    suffices p ∈ L ∩ outside c from this.1
    rw [N.piece.result.windows]
    exact Or.inl ⟨(d+δ/2,1),⟨⟨by linarith,show d+δ/2 < d+δ by linarith⟩,one_pos⟩,rfl⟩
  have he := (M.four_rays.2.1 _ hu).symm
  simp only [characteristicSector,wakeMark,direction_periodic] at he
  exact he.trans (N.four_rays.2.1 _ hv)

theorem straighten_change_wake (h : WakeData a b m w) (g : WakeData d e n w)
    (he : StraightensTo a b m w c z) : StraightensTo d e n w c z := by
  obtain rfl := Nat.succ.inj (order_unique (root_portrait h).1 (root_portrait g).1)
  rcases he with hr | ⟨hne,hc,x,U,D,V,M,H,hH⟩
  · exact Or.inl hr
  have hw := (((return_locus_iff h).mp hc).resolve_left hne).1
  have hw' := (same_wake h g).subset hw
  obtain ⟨y,L,B,W,N⟩ := milnor_geometry g M.piece.gap.landing.parameter hw'
  obtain rfl := same_piece h g M N
  exact Or.inr ⟨hne,(N.tests g hw').1.mpr ((M.tests h hw).1.mp hc),y,U,B,W,N,H,hH⟩

/-- All representatives, including those outside the normalized interval,
give exactly the same inverse relation for arbitrary parameters. -/
theorem Root.wake_action (P : Root) (h : WakeData a b m P.point) :
    P.Acts c z ↔ StraightensTo a b m P.point c z := by
  have hp := order_unique P.parabolic (root_portrait h).1
  have hn := Root.nontrivial.mp (show 1 < P.time by rw [hp]; exact wake_long h)
  rw [Root.acts_iff hn]
  exact ⟨straighten_change_wake (Root.frame hn).wake h,straighten_change_wake h (Root.frame hn).wake⟩

theorem boundary_lift (h : WakeData a b m w) (hz : z ∈ frontier mandelbrotSet) :
    ∃ c ∈ closure componentUnion, StraightensTo a b m w c z := by
  obtain ⟨f,_,hf,_⟩ := Root.boundary_action hz
  let P : Root := ⟨w,m+1,(root_portrait h).1⟩
  exact ⟨f P,(hf P).1,(P.wake_action h).mp (hf P).2⟩

end LeanLibrary.Tuning
