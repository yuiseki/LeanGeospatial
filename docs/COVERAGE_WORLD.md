# Coverage ledger: spatial worlds (scenes, free space, visibility)

Validity of whole scenes rather than single relations. Status:
**Complete**, **Partial**, **Counterexample**, **Not Started**, **Blocked**.
Module `LeanGeospatial/World/Scene.lean`.

| # | Topic | Status | Main names | Limitations |
| --- | --- | --- | --- | --- |
| W1 | Scenes as families of regions; validity as satisfaction of explicit constraints | Complete | `Constraint`, `Constraint.holds`, `Valid` | constraint language: within, disjoint, intersects, covered-by, nonempty |
| W2 | Overlap, containment and contact allowed in valid scenes | Complete | example in `Scene.lean` | |
| W3 | Invariance under a common bijection (rigid motion, homeomorphism) | Complete | `Constraint.holds_image`, `valid_image_equiv` | |
| W4 | Local deformations can break relations; small motions with clearance cannot | Counterexample + Complete | `deformation_breaks_disjoint`; `disjoint_image_of_clearance` (displacement `< c/2` with clearance `c` keeps disjointness), `clearance_sharp` (`c/2` is sharp) | sufficient conditions for `within` and `intersects` under deformation not formalised |
| W5 | Occupied and free space; reachability | Partial | `occupied`, `free`, `free_mono`, `disjoint_free_occupied`; `free_not_preconnected` (nonempty free space can be disconnected) | sufficient conditions for connectivity of free space and path planning completeness not formalised |
| W6 | Configuration obstacle for translations = Minkowski difference | Complete | `cobs`, `cobs_eq_sub`, `mem_cobs_iff` | rotations, swept volume, dynamic feasibility not modelled |
| W7 | Visibility and occlusion (set-theoretic) | Partial | `Visible`, `visible_comm`, `Visible.mono`, `not_visible_of_mem`, `visible_segment` | first-hit surface, depth order, camera frustum not formalised |
| W8 | RCC8 constraint networks: soundness of path consistency | Complete (existing) | `Graph.propagateCheck_entailed`, `Graph.propagateCheck_possible` | realisability (constructing geometry) and incompleteness for disjunctive networks not formalised |
| W9 | Spatial networks (embedded graphs, planarity, network distance) | Partial | `walkLength`, `dist_le_walkLength` (network distance at least straight-line distance), `walkLength_append`, `walkLength_reverse`, `not_reachable_bot` | planarity of the embedding and shortest-path optimality not formalised |
