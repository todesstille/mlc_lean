module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem short_branch {p d : ℕ} {c z : ℂ} {x y : ℂ → ℂ} (hd : d ∣ p)
    (hu : ∀ᶠ w in 𝓝 ((c,z) : ℂ × ℂ), (quadraticMap w.1)^[p] w.2 = w.2 → x w.1 = w.2)
    (hy : ContinuousAt y c) (hz : y c = z)
    (he : ∀ᶠ a in 𝓝 c, (quadraticMap a)^[d] (y a) = y a) :
    ∀ᶠ w in 𝓝 ((c,z) : ℂ × ℂ), (quadraticMap w.1)^[p] w.2 = w.2 →
      (quadraticMap w.1)^[d] w.2 = w.2 := by
  -- BEGIN PROOF
  let graph (a : ℂ) : ℂ × ℂ := (a, y a)
  have hg : ContinuousAt graph c := continuousAt_id.prodMk hy
  have hg0 : graph c = (c, z) := by simp [graph, hz]
  have hlim : Tendsto graph (𝓝 c) (𝓝 (c, z)) := by
    simpa only [hg0] using hg.tendsto
  have hxy : x =ᶠ[𝓝 c] y := by
    filter_upwards [hlim.eventually hu, he] with a ha hret
    have hshort : IsPeriodicPt (quadraticMap a) d (y a) := hret
    exact ha (hshort.trans_dvd hd)
  have hfst : Tendsto (fun w : ℂ × ℂ => w.1) (𝓝 (c, z)) (𝓝 c) :=
    continuous_fst.continuousAt
  filter_upwards [hu, hfst.eventually hxy, hfst.eventually he] with w huniq heq hshort
  intro hw
  have hw' : y w.1 = w.2 := heq.symm.trans (huniq hw)
  rw [← hw']
  exact hshort
  -- END PROOF

end LeanLibrary.HyperbolicComponents
