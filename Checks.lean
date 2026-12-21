module

import MlcLean
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
Run with `lake env lean Checks.lean` after `lake build`.
A renamed declaration or a dependency on an unlisted axiom is an error.
This checks logical dependencies. Read the theorem types for their assumptions.
-/

public meta section

open Lean Elab Command

elab "check_mlc " n:ident : command => do
  let decl ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let deps ← Lean.collectAxioms decl
  for a in deps do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwErrorAt n "{decl} depends on the unexpected axiom {a}"
  logInfo m!"{decl}  {deps}"

-- Part I
check_mlc MlcLean.Paper1.main
check_mlc MlcLean.Paper1.finiteCriterion
check_mlc MlcLean.Paper1.first_paper
check_mlc MlcLean.Paper1.linear_copies
check_mlc MlcLean.Paper1.example_one_third
check_mlc MlcLean.Paper1.fixed_size
check_mlc MlcLean.Paper1.fixed_start
check_mlc MlcLean.Paper1.block_comparison
check_mlc LeanLibrary.EscapePaths.supply
check_mlc LeanLibrary.EscapePaths.signed_copies

-- Part II, including the conditional theorems and unconditional last jump
check_mlc MlcLean.Paper2.estimates
check_mlc MlcLean.Paper2.second_paper
check_mlc MlcLean.Paper2.inputsAt
check_mlc MlcLean.Paper2.lastJump
check_mlc MlcLean.Paper2.boundedDropLimit
check_mlc MlcLean.Paper2.local_tail
check_mlc LeanLibrary.UniformCopyRate.theorem_A
check_mlc LeanLibrary.RelativeAccuracy.theorem_B
check_mlc LeanLibrary.CopyDiameterLimit.limit
check_mlc LeanLibrary.BoundedDropLimit.sum_bound
check_mlc LeanLibrary.LastJumpAccuracy.limit
check_mlc MlcLean.Paper2.on_chart
check_mlc MlcLean.Paper2.summed
check_mlc LeanLibrary.DirichletLoss.corollary
check_mlc MlcLean.Paper2.far

-- Selected results for reuse
check_mlc MlcLean.Literature.Milnor.milnor_seven
check_mlc MlcLean.Literature.Milnor.uniformization_closed
check_mlc MlcLean.Literature.Milnor.chain_from_main
check_mlc MlcLean.Literature.Milnor.milnor_8_1
check_mlc MlcLean.Literature.Milnor.milnor_geometry
check_mlc MlcLean.Literature.Milnor.milnor_connected_return
check_mlc MlcLean.Literature.Milnor.portrait_locus_eq
check_mlc MlcLean.Literature.Milnor.simple_at_level
check_mlc MlcLean.Literature.Milnor.tower_simply_renormalizable
check_mlc MlcLean.Literature.Milnor.milnor_8_2
check_mlc MlcLean.Literature.Straightening.quadratic_straightening
check_mlc MlcLean.Literature.Straightening.connected_straightening
check_mlc MlcLean.Literature.Straightening.milnor_straightening
check_mlc MlcLean.Literature.Straightening.tower_locus
check_mlc MlcLean.Literature.Straightening.tower_product
check_mlc MlcLean.Literature.Straightening.orbit_tuning
check_mlc MlcLean.Literature.Straightening.tower_limit_homeomorphism
check_mlc MlcLean.Literature.Straightening.product_copy
check_mlc MlcLean.Literature.Schleicher.local_at_trivial_fiber
check_mlc MlcLean.Literature.Schleicher.periodic_singleton_iff
check_mlc MlcLean.Literature.Schleicher.shrinking_iff_fiber
check_mlc MlcLean.Literature.Schleicher.local_of_shrinking
check_mlc MlcLean.Literature.CheraghiShishikura.secondDeriv_disk
check_mlc MlcLean.Literature.CheraghiShishikura.lemma_3_10
check_mlc MlcLean.Literature.CheraghiShishikura.lemma_3_10_a
check_mlc MlcLean.Literature.CheraghiShishikura.both_parts
check_mlc MlcLean.Literature.CheraghiShishikura.lemma_3_12

-- The two comparison problems have different hypotheses.
check_mlc MlcLean.Counterexamples.CheraghiShishikura.full_exterior_counterexample
check_mlc MlcLean.Counterexamples.CheraghiShishikura.projected_comparison
check_mlc MlcLean.Counterexamples.CheraghiShishikura.matched_projection
