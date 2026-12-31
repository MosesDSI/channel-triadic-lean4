import ChannelTriadic.ChannelGraph
import ChannelTriadic.TriadicChannel21

/-!
  RefereeCheck.lean — Stock-Lean zero-trust (`--trust=0`) headline verification file.
  Zero meta-code, zero custom scripts: purely `#check` + `#print axioms` on the 21 headline
  theorems and load-bearing negative controls across `ChannelGraph` and `TriadicChannel21`.
  Run: `lake env lean --trust=0 RefereeCheck.lean`
-/

open ChannelTriadic

-- Part 1: Finite Channel Capacity & Cut-Resistance (`ChannelGraph.lean`)
#check @cut_hit_at_most_one
#print axioms cut_hit_at_most_one

#check @cut_surviving_paths
#print axioms cut_surviving_paths

#check @cut_resistance_of_disjoint_paths
#print axioms cut_resistance_of_disjoint_paths

#check @single_path_fragile
#print axioms single_path_fragile

#check @two_paths_survive_any_single_cut
#print axioms two_paths_survive_any_single_cut

#check @exists_k_cut_resistant_channel
#print axioms exists_k_cut_resistant_channel

#check @shared_bottleneck_breaks_resilience
#print axioms shared_bottleneck_breaks_resilience

-- Part 2: Pure Additive Pairwise Channels & `S3` Parity (`TriadicChannel21.lean`)
#check @two_mul_edgeCount
#print axioms two_mul_edgeCount

#check @edgeCount_4
#print axioms edgeCount_4

#check @edgeCount_7
#print axioms edgeCount_7

#check @det3DZ_swap12
#print axioms det3DZ_swap12

#check @det3_triadic_orbit
#print axioms det3_triadic_orbit

#check @det3_214_eq_neg21
#print axioms det3_214_eq_neg21

#check @det3_214_swap_eq_pos21
#print axioms det3_214_swap_eq_pos21

#check @det3_repeated_collapses
#print axioms det3_repeated_collapses

#check @det3_zero_sum_collapses
#print axioms det3_zero_sum_collapses

-- Part 3: Universal `Omega_m` Tri-Partition Optimality (ALL `m : Nat`) & 21 Triple-Lock
#check @omega_decompose
#print axioms omega_decompose

#check @universal_center_exact
#print axioms universal_center_exact

#check @universal_tripartition_optimality
#print axioms universal_tripartition_optimality

#check @omega3_center_11_exact
#print axioms omega3_center_11_exact

#check @channel_21_triple_lock
#print axioms channel_21_triple_lock
