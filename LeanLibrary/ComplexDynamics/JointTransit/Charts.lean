module

public import LeanLibrary.ComplexDynamics.JointTransit.Joint

/-! JointTransit — Charts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.JointTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

open LeanLibrary.BasinTransit

open LeanLibrary.IncomingBasin LeanLibrary.ExteriorLogarithm LeanLibrary.InteriorRooms
open LeanLibrary.TrappedReturn

open LeanLibrary.CuspInterior

theorem local_uniform {E F : Type*} [MetricSpace E] [MetricSpace F] {U : Set E}
    {f : ℕ → E → F} {g : E → F}
    (h : ∀ x ∈ U, Tendsto (fun p : ℕ × E => f p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x))) :
    TendstoLocallyUniformlyOn f g atTop U := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
  obtain ⟨A,hA,B,hB,hH⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (h x hx) _ (half_pos hε))
  refine ⟨{y | B y} ∩ U,by rw [inter_comm];exact inter_mem_nhdsWithin _ hB,?_⟩
  filter_upwards [hA] with n hn
  intro y hy
  have hh : Tendsto (fun n => f n y) atTop (𝓝 (g y)) :=
    (h y hy.2).comp (tendsto_id.prodMk tendsto_const_nhds)
  have he : dist (g y) (g x) ≤ ε/2 :=
    le_of_tendsto (hh.dist tendsto_const_nhds) (hA.mono fun m hm => (hH hm hy.1).le)
  refine (dist_triangle _ (g x) _).trans_lt ?_
  rw [dist_comm (g x) (f n y)]
  exact (add_lt_add_of_le_of_lt he (hH hn hy.1)).trans_eq (add_halves ε)

def coord (w : ℂ) := limUnder atTop (displacement w)

def lavaurs (t w : ℂ) := trace (t + coord w)

theorem represents (hw : w ∈ basin) : incoming w (coord w) := by
  obtain ⟨s,hs,_⟩ := available hw
  rw [coord,(hs : Tendsto _ _ _).limUnder_eq]
  exact hs

theorem coord_eq (hs : incoming w s) : coord w = s :=
  (show Tendsto (displacement w) atTop (𝓝 s) from hs).limUnder_eq

theorem abel (hw : w ∈ basin) : coord (quadraticMap (1/4) w) = coord w + 1 :=
  coord_eq (shifted (represents hw))

theorem transit_joint (hw : w ∈ basin) (t : ℂ) :
    Tendsto (fun p : ℕ × ℂ × ℂ => (quadraticMap (plane p.1 p.2.1))^[p.1+1] p.2.2)
      (atTop ×ˢ 𝓝 (t,w)) (𝓝 (lavaurs t w)) := by
  refine joint (p := (t,w)) (q := lavaurs t w) (f := fun n (x : ℂ × ℂ) => (quadraticMap (plane n x.1))^[n+1] x.2) fun u hu => ?_
  rw [nhds_prod_eq] at hu
  exact transit (u := fun n => (u n).1) (v := fun n => (u n).2) (t := t) hu.fst hu.snd (represents hw)

end LeanLibrary.JointTransit
