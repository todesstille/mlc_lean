module

public import LeanLibrary.ComplexDynamics.SatelliteSector.Closed
public import LeanLibrary.ComplexDynamics.SatelliteSector.Rotation
public import LeanLibrary.ComplexDynamics.SatelliteSector.Range
public import LeanLibrary.ComplexDynamics.SatelliteSector.Times
public import LeanLibrary.ComplexDynamics.SatelliteSector.Neighborhood

public section
noncomputable section

namespace LeanLibrary.SatelliteSector

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteRootData
open LeanLibrary.CharacteristicPair LeanLibrary.NeutralChords LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods LeanLibrary.ChildInWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.SatelliteWakeMark LeanLibrary.DynamicalRays

variable {n q m : ℕ} {H J : Set ℂ} {θ : ℚ} {r : ℂ}

theorem sector_of_root (h : IsRoot (m+1) J r) (hs : n < m+1) (hm : 1 < m+1)
    (ht : ∀ x, UnitTime r x (m+1) →
      minimalPeriod (quadraticMap r) x = n ∧ value n (r,x) = rotation θ) :
    ∃ x a b f, SectorData n m J θ r x a b f := by
  obtain ⟨x,a,b,hx,hw,hg,hk,ha⟩ := characteristic_pair h.2.2 hm
  obtain ⟨hp,hv⟩ := ht _ hx.time
  obtain ⟨f,hf⟩ := satellite_wake_branch h.2.2 hx.time hp hs hg hk
  obtain ⟨hi,hj,_⟩ := child_in_wake h hx.time hg hk
  exact ⟨x,a,b,f,h,hs,hw,ha,hk,hi,hj,hf,branch_rotation hf hv,portrait_closed hk hg hf⟩

theorem sector_of_step (hn : 0 < n) (hq : 1 < q) (hl : IsPrimitiveRoot (rotation θ) q)
    (h : Step n q H θ (J,r)) :
    ∃ m x a b f, n*q = m+1 ∧ SectorData n m J θ r x a b f := by
  obtain ⟨hr,ht⟩ := root_data hn hq hl h
  obtain ⟨m,he,hm,hs⟩ := larger_period hn hq
  rw [he] at hr ht
  obtain ⟨x,a,b,f,hf⟩ := sector_of_root hr hs hm ht
  exact ⟨m,x,a,b,f,he,hf⟩

theorem rational_sector (hn : 0 < n) (hq : 1 < θ.den) (hh : IsHypComponent n H) :
    ∃ J r m x a b f, Step n θ.den H θ (J,r) ∧ n*θ.den = m+1 ∧ SectorData n m J θ r x a b f := by
  obtain ⟨⟨J,r⟩,h,_⟩ := rational_step hn hq hh
  obtain ⟨m,x,a,b,f,he,hf⟩ := sector_of_step hn hq (angle_order θ) h
  exact ⟨J,r,m,x,a,b,f,h,he,hf⟩

end LeanLibrary.SatelliteSector
