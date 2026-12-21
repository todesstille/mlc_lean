module

public import LeanLibrary.ComplexDynamics.Tuning.PeriodObstruction

/-! Angles admitted by an entire satellite tower and their parameter impressions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.DiskRadical LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.MandelbrotUniformization

variable {c z u v : ℂ} {m i j N : ℕ}

open LeanLibrary.TowerCriticalVisits

variable {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}

def levelAngles (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :=
  angularCantor (S i).a (S i).b (S i).m

def levelTrace (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :=
  closure (periodicTrace (S i).a (S i).b (S i).m (roots i))

theorem trace_nesting (h : SatelliteChain p B θ roots) (S : ∀ i, LevelSector p B θ roots i) :
    Antitone (levelTrace S) :=
  fun _ _ hij => closure_mono fun _ hz => ⟨level_nesting h S hij hz.1,hz.2⟩

theorem angular_nesting (h : SatelliteChain p B θ roots) (S : ∀ i, LevelSector p B θ roots i) :
    Antitone (levelAngles S) := by
  intro i j hij
  unfold levelAngles
  rw [← trace_projection (S i).data.wake,← trace_projection (S j).data.wake]
  exact image_mono (trace_nesting h S hij)

theorem angular_limit_exists (h : SatelliteChain p B θ roots) (S : ∀ i, LevelSector p B θ roots i) :
    (⋂ i, levelAngles S i).Nonempty := by
  have hc (i : ℕ) : IsCompact (levelAngles S i) := cantor_compact _ _ _
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun i => angular_nesting h S (Nat.le_succ i)) _ (hc 0) (fun i => (hc i).isClosed)
  intro i
  exact ⟨direction (S i).a,(edges_return (N:=1) (S i).data.wake (Or.inl rfl)).2⟩

theorem no_eventual_period (h : SatelliteChain p B θ roots) (S : ∀ i, LevelSector p B θ roots i)
    (hu : u ∈ ⋂ i, levelAngles S i) : Injective (fun i : ℕ => squareIter i u) := by
  have hh (i j : ℕ) (hl : i < j) (he : squareIter i u = squareIter j u) : False := by
    have hd := late_repeat (S j).data.wake (mem_iInter.mp hu j) hl he
    rw [← (S j).length] at hd
    have hb := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hd
    have ht : j+1 ≤ p (j+1) := (all_strict h (all_positive h)).id_le (j+1)
    omega
  intro i j he
  rcases lt_trichotomy i j with hl|hl|hl
  · exact (hh i j hl he).elim
  · exact hl
  · exact (hh j i hl he.symm).elim

/-- A common parameter for all levels can be chosen for each direction
in the nested angular limit. The closure is taken jointly in the two
variables, so this conclusion does not identify a radial limit. -/
theorem tower_impression (h : SatelliteChain p B θ roots) (S : ∀ i, LevelSector p B θ roots i)
    (hu : u ∈ ⋂ i, levelAngles S i) :
    ∃ c ∈ ⋂ i, levelLocus S i, (∀ i, (u,c) ∈ levelTrace S i) ∧
      MapClusterPt c (𝓝[puncturedBall] u) mandelPoint := by
  let T (i : ℕ) := levelTrace S i ∩ Prod.fst ⁻¹' ({u} : Set ℂ)
  have hc (i : ℕ) : IsCompact (T i) := (trace_compact (S i).data.wake).inter_right
    (isClosed_singleton.preimage continuous_fst)
  have hn (i : ℕ) : (T i).Nonempty := by
    obtain ⟨z,hz,he⟩ := (trace_projection (S i).data.wake).symm.subset (mem_iInter.mp hu i)
    exact ⟨z,hz,he⟩
  obtain ⟨⟨v,c⟩,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun i => inter_subset_inter (trace_nesting h S (Nat.le_succ i)) (Subset.refl _)) hn
    (hc 0) (fun i => (hc i).isClosed)
  have he : v = u := (mem_iInter.mp hz 0).2
  subst v
  have hh (i : ℕ) : (u,c) ∈ levelTrace S i := (mem_iInter.mp hz i).1
  exact ⟨c,mem_iInter.mpr fun i => (trace_bound (S i).data.wake (hh i)).2,hh,trace_impression (hh 0)⟩

end LeanLibrary.Tuning
