# Coverage ledger: spatial worlds (scenes, free space, visibility)

Validity of whole scenes rather than single relations. Status:
**Complete**, **Partial**, **Counterexample**, **Not Started**, **Blocked**.
Module `LeanGeospatial/World/Scene.lean`.

| # | Topic | Status | Main names | Limitations |
| --- | --- | --- | --- | --- |
| W1 | Scenes as families of regions; validity as satisfaction of explicit constraints | Complete | `Constraint`, `Constraint.holds`, `Valid` | constraint language: within, disjoint, intersects, covered-by, nonempty |
| W2 | Overlap, containment and contact allowed in valid scenes | Complete | example in `Scene.lean` | |
| W3 | Invariance under a common bijection (rigid motion, homeomorphism) | Complete | `Constraint.holds_image`, `valid_image_equiv` | |
| W4 | Local deformations can break relations; small motions with clearance cannot | Counterexample + Complete | `deformation_breaks_disjoint`; `disjoint_image_of_clearance` (displacement `< c/2` with clearance `c` keeps disjointness), `clearance_sharp` (`c/2` is sharp); `within_of_margin` (containment with margin `r` survives motions below `r`) | a sufficient condition for `intersects` under deformation not formalised |
| W5 | Occupied and free space; reachability | Partial | `occupied`, `free`, `free_mono`, `disjoint_free_occupied`; `free_not_preconnected` (nonempty free space can be disconnected) | sufficient conditions for connectivity of free space and path planning completeness not formalised |
| W6 | Configuration obstacle for translations = Minkowski difference | Complete | `cobs`, `cobs_eq_sub`, `mem_cobs_iff` | rotations, swept volume, dynamic feasibility not modelled |
| W7 | Visibility and occlusion (set-theoretic) | Partial | `Visible`, `visible_comm`, `Visible.mono`, `not_visible_of_mem`, `visible_segment` | first-hit surface, depth order, camera frustum not formalised |
| W8 | RCC8 constraint networks: soundness of path consistency | Complete (existing) | `Graph.propagateCheck_entailed`, `Graph.propagateCheck_possible` | realisability (constructing geometry) and incompleteness for disjunctive networks not formalised |
| W9 | Spatial networks (embedded graphs, planarity, network distance) | Partial | `walkLength`, `dist_le_walkLength` (network distance at least straight-line distance), `walkLength_append`, `walkLength_reverse`, `not_reachable_bot` | planarity of the embedding and shortest-path optimality not formalised |
| W10 | Generalised displacement budgets: per-object and per-step bounds `c − Σ (δAₖ + δBₖ)`, state-dependent bounds, infinite summable sequences, isometries cost nothing, random budgets with violation probability bounds (Markov) | Complete | `Sep`, `Sep.image`, `Sep.image_isometry`, `run`, `sep_run`, `disjoint_run`, `sep_run_uniform`, `disjoint_run_of_summable`, `violation_subset`, `violation_le`, `violation_le_integral` (`World/Budget.lean`) | for disjointness; no independence assumed anywhere; correlated transformations covered because the bounds are deterministic per sample |
| W11 | Robust and fragile relations | Complete + Counterexample | `within_of_margin`; `touch_unstable` (contact destroyed by every positive translation), `zero_clearance_unstable` (disjoint at distance 0, overlapping after every small translation) | Hausdorff-distance and signed-distance formulations not formalised |
| W12 | Collision checking between sample times | Counterexample + Complete | `discrete_free_not_continuous` (free at sample times, colliding in between, for every step), `free_near_sample` (speed bound `v` and clearance `> v h` suffice) | rotations, swept volumes, SE(3) configuration obstacles not formalised |
