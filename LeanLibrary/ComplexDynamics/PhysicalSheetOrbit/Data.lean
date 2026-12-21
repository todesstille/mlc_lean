module

public import LeanLibrary.ComplexDynamics.SheetProfiles.Result

/-! Trace the preimages of physical exterior points along an actual infinite address. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalSheetOrbit



open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.DynamicalRays LeanLibrary.RayOrder LeanLibrary.KernelEdges
open LeanLibrary.ClosedRay LeanLibrary.Tuning LeanLibrary.ExteriorPolygon
open LeanLibrary.SideRectangles
variable {E J : ℂ → ℂ} {L : ℂ × ℂ → ℂ} {z w u v : ℂ} {a b t : ℝ}
open LeanLibrary.ExternalCoordinate LeanLibrary.RayReciprocity LeanLibrary.OrientedSectors

open LeanLibrary.OrderedExteriorLift
variable {f g : ℝ → ℂ} {η : ℝ}

open LeanLibrary.RayScalingEnds
open LeanLibrary.RationalLanding
variable {q : ℤ} {s : ℝ}

open LeanLibrary.BinaryRayOrder
open LeanLibrary.MilnorGeometry LeanLibrary.Surgery LeanLibrary.TrappedReturn
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.RationalLanding LeanLibrary.FourRayReturn
open LeanLibrary.ExternalEscape LeanLibrary.ReturnLocus LeanLibrary.WakeBoundary
open LeanLibrary.PolygonCorrespondence
variable {c e x y r : ℂ} {m n : ℕ} {U D W : Set ℂ} {H : ℂ ≃ₜ ℂ}
open LeanLibrary.MarkedWake LeanLibrary.ExternalApproximants

open LeanLibrary.PhysicalRayClocks
open LeanLibrary.ExternalPotential LeanLibrary.SectorTruncation LeanLibrary.ConnectedSublevel
variable {J₀ : Set ℂ} {B : ℝ} {k : ℕ}

open LeanLibrary.DeepRayWindows

open LeanLibrary.ClosedWindowDigits

open LeanLibrary.RescaledWindows LeanLibrary.BinarySheetShift LeanLibrary.SheetAddresses
open LeanLibrary.ExteriorSheets LeanLibrary.PeriodExtension LeanLibrary.HalfPlaneSheets
variable {p : ℕ} {M : ℂ} {V : ℂ → ℂ}
local notation "𝓐" => Atlas e p M V (seriesAt e)
local notation "𝓕" => Family e p M V (seriesAt e)

open LeanLibrary.SheetProfiles

open LeanLibrary.PhysicalInversion LeanLibrary.KoenigsGerms LeanLibrary.StabilizedBranches
open LeanLibrary.LiftDifferentials LeanLibrary.ExteriorPiece

/-- The data for comparison at one marked orbit. The hybrid needs
no added condition on its behavior in the escaping set. -/
structure TraceData (c e : ℂ) (p : ℕ) (M : ℂ) (V : ℂ → ℂ) where
  A : Atlas e p M V (seriesAt e)
  H : ℂ ≃ₜ ℂ
  a : ℝ
  b : ℝ
  m : ℕ
  x : ℂ
  y : ℂ
  r : ℂ
  U : Set ℂ
  D : Set ℂ
  W : Set ℂ
  data : Data c e a b m x y r U D W H
  L : ℂ × ℂ → ℂ
  q : ℤ
  log : ChordLog (diskTransfer c e H) L
  base : Base L a b (shoulderLevel (m+1)) q
  Y : ℂ ≃ₜ ℂ
  P : ℂ
  u : ℂ → ℂ
  v : ℂ → ℂ
  X : ℂ
  linear : Linear ((quadraticMap c)^[(m+1)*p]) X (Complex.exp P) u v
  match_pt : H X = A.origin
  lift : Lift (u ∘ H.symm ∘ V) (A.coord ∘ H ∘ v) Y M P

variable (R : TraceData c e p M V)

def level (d : 𝓕) (l : ℕ) := d.val.1+l*p

def angle (d : 𝓕) (n : ℕ) (s : ℝ) :=
  pullWord R.a R.b R.m (word R.A d n) s

def height (n : ℕ) (t : ℝ) := shoulderLevel (R.m+1)^n*t

def prior (d : 𝓕) (n : ℕ) (s t : ℝ) :=
  PhysicalRayClocks.ray c (angle R d n s) (height R n t)

def model (d : 𝓕) (s t : ℝ) := view R.A R.L R.a R.b R.m R.q d s t

def entry (d : 𝓕) (s t : ℝ) := R.Y (R.A.map d (model R d s t))

theorem level_large (d : 𝓕) (hp : 0 < p) : Tendsto (level d) atTop atTop := by
  refine tendsto_atTop_mono (f:=id) ?_ tendsto_id
  exact fun l => (Nat.le_mul_of_pos_right _ hp).trans (Nat.le_add_left _ _)

theorem prior_zero (d : 𝓕) (s t : ℝ) : prior R d 0 s t = PhysicalRayClocks.ray c s t := by
  simp [prior,angle,pullWord,height]

theorem angle_next (d : 𝓕) (n : ℕ) (s : ℝ) :
    angle R d (n+1) s = pullAngle R.a R.b R.m
      (bit R.A ((BinarySheetShift.up R.A)^[n] d)) (angle R d n s) := by
  simp only [angle,word,pullWord,Fin.cons_zero,Fin.cons_succ]

theorem prior_step (d : 𝓕) (n : ℕ) (s : ℝ) (ht : 0 < t) :
    (quadraticMap c)^[R.m+1] (prior R d (n+1) s t) = prior R d n s t := by
  rw [prior,prior,angle_next,height,height,pow_succ',mul_assoc]
  exact R.data.ray_action _ _ (mul_pos (pow_pos (shoulder_pos _) n) ht)

end LeanLibrary.PhysicalSheetOrbit
