# Chapter 12 · Metric spaces

Source: Terence Tao, *Analysis II*, Hindustan Book Agency, 2006, printed pages 389–419. References below are to the supplied edition.

## Numbered results

| Source | Lean declarations |
| --- | --- |
| 12.1.1–2 | `tendsto_iff_dist_to_zero`, `metric_axioms` |
| 12.1.4–7, 12.1.9, 12.1.11 | `real_dist_eq_abs`, `subtype_distance`, `euclidean_distance_formula`, `taxicab_distance_formula`, `sup_distance_formula`, `DiscreteMetric`, `discrete_dist` |
| 12.1.14, 12.1.18–20 | `tendsto_iff_eventually_dist`, `finite_lp_tendsto_iff_coordinatewise`, `discrete_tendsto_iff`, `limit_unique` |
| 12.2.1, 12.2.3, 12.2.5, 12.2.8–9 | `mem_open_ball`, `real_ball_eq_interval`, `mem_interior_iff_ball`, `mem_boundary_iff`, `discrete_clopen`, `adherent_iff_ball_meets` |
| 12.2.10–12 | `adherent_iff_interior_or_boundary`, `adherent_iff_seq_limit`, `closure_descriptions`, `open_iff_no_boundary_points`, `closed_iff_contains_boundary` |
| 12.2.15(a–h) | `open_iff_contains_ball`, `closed_iff_seq_closed`, `ball_singleton_complement_properties`, `open_closed_family_rules`, `interior_closure_extremal` |
| 12.3.3–4 | Induced subtype topology, `relative_open_iff`, `relative_closed_iff` |
| 12.4.1, 12.4.3–7 | `StrictMono` index maps, `subsequence_preserves_limit`, `sequence_limit_point_iff`, `sequence_limit_point_iff_subseq`, `cauchy_iff_dist`, `convergent_is_cauchy` |
| 12.4.9–10, 12.4.12 | `cauchy_tendsto_of_subseq`, `complete_iff_all_cauchy_converge`, `complete_subtype_closed`, `closed_subtype_complete` |
| 12.5.1, 12.5.3, 12.5.5–7 | `compact_iff_seq_compact`, `bounded_iff_subset_ball`, `compact_set_properties`, `finite_lp_heine_borel` |
| 12.5.8–10 | `compact_finite_subcover`, `nested_compacts_nonempty`, `subset_compact_iff_closed`, `finite_union_compact`, `finite_set_compact` |

## Exercises

| Source | Lean declarations |
| --- | --- |
| 12.1.1–4 | `tendsto_iff_dist_to_zero`, `real_dist_eq_abs`, the four `metric_axiom_*_independent` results, `subtype_distance` |
| 12.1.5–11 | `lagrange_identity`, `finite_cauchy_schwarz`, `finite_euclidean_triangle`, the three distance formulas and their metric instances, `finite_l1_l2_bounds`, `finite_sup_l2_bounds`, `discrete_dist` |
| 12.1.12–16 | `finite_lp_tendsto_iff_coordinatewise`, `discrete_tendsto_iff`, `limit_unique`, `l1AsSup_dist_le`, `l1_tendsto_implies_sup`, `sup_convergent_not_l1_convergent`, `tendsto_dist_of_tendsto` |
| 12.2.1–4 | `discrete_clopen` and the ensuing interior and boundary identities, the results for 12.2.10 and 12.2.15 above, `open_ball_subset_closed`, `real_open_ball_ne_closed` |
| 12.3.1 | `relative_closed_iff` |
| 12.4.1–7 | `subsequence_preserves_limit`, `sequence_limit_point_iff_subseq`, `convergent_is_cauchy`, `cauchy_tendsto_of_subseq`, `sequence_limit_point_adherent`, `range_adherent_not_sequence_limit`, `cauchy_limit_point_unique`, `complete_subtype_closed`, `closed_subtype_complete` |
| 12.4.8 | `formalLimit`, `formalLimit_eq_iff`, `tendsto_dist_formalLimit`, `completion_is_complete_dense_isometry`, `formalLimit_surjective`, `formalLimit_agrees`, `SequenceCompletion`, `tendsto_sequenceCompletion_dist`, `sequenceCompletionCoe_isometry`, `sequenceCompletionCoe_dense` |
| 12.5.1–5 | `real_bounded_iff_subset_interval`, `compact_set_properties`, `finite_lp_heine_borel`, `continuous_image_open_counterexample`, `continuous_image_closed_counterexample` |
| 12.5.6–10 | `nested_compacts_nonempty`, the results for 12.5.10 above, `unit_vectors_closed_bounded_not_compact`, `compact_iff_every_seq_has_limit_point`, `totally_bounded_compact_criteria` |
| 12.5.11–15 | `compact_iff_finite_subcover`, completeness of `DiscreteMetric`, `discrete_compact_iff_finite`, `compact_rectangle`, `compact_has_closest_point`, `compact_finite_intersection`, `finite_intersection_noncompact_counterexample` |

## Additional examples and exact metric formulations

| Source | Lean declarations |
| --- | --- |
| 12.1.13 | `graph_shortest_walk_metric` |
| 12.1.16–17 | `tendsto_delete_prefix`, `reciprocal_diagonal_converges`, `reciprocal_diagonal_discrete_not_convergent` |
| 12.2.2, 12.2.7–8 | `discrete_ball_one`, `discrete_ball_gt_one`, `half_open_interval_parts`, `discrete_set_parts` |
| 12.3.2 | `half_open_interval_relative_closed` |
| 12.4.8, 12.4.11 | `irrational_rational_cauchy`, `pi_rational_cauchy` |
| Exercises 12.5.10 and 12.5.13 | `totally_bounded_iff_finite_ball_cover`, `compact_euclidean_rectangle` |

## Conventions and remaining details

- Sequences start at zero. Subsets of metric spaces carry Mathlib's inherited metric.
- The compactness and completeness equivalences connect Mathlib's filter and open-cover definitions to the sequential definitions in the source.
- Exercise 12.4.8 constructs the quotient of Cauchy representatives under vanishing termwise distance. The quotient distance agrees with the limit of termwise distances. The proof equips the quotient with a complete metric by identifying it isometrically with Mathlib's completion.
- Exercise 12.5.13 is stated both for the max-metric product and for the Euclidean metric on two coordinates.
- The shortest-walk example uses a connected undirected graph. The exact decimal truncations of π are Cauchy in the rationals, converge to π in the reals, and have no rational limit. The spherical intrinsic distance, and some illustrative computations and remarks remain open. Example 12.3.1 is covered by `horizontal_segment_relative_open`.

## Quokka

The chapter PDF was extracted into 123 entries and submitted for statement and proof generation. The [Quokka job](https://quokka.reaslab.io/projects/38badbf3-206e-56c1-81bb-b12d1ad3cc43) is separate from the locally elaborated proofs. Generated artifacts require comparison with the source and a Lean build before inclusion.

The five sections were also submitted separately as Markdown to bypass the PDF OCR stage. This is an extraction retry.
