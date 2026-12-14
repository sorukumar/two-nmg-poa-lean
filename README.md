# Sharp Price of Anarchy and Tree-Conjecture Thresholds for the 2-Neighborhood Maximization Game (Lean 4)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25176603.svg)](https://doi.org/10.5281/zenodo.25176603)

A complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization proving sharp Price of Anarchy (PoA) bounds and Tree-Conjecture threshold bounds for the **2-Neighborhood Maximization Game (2-NMG)** introduced by De La Haye, Lenzner, Schmand, and Schröder ([CIAC 2025, arXiv:2502.06561](https://arxiv.org/abs/2502.06561)).

## Summary of Compared Theorems

In the 2-NMG, $n$ selfish agents $V$ choose edge-buying strategies $S_u \subseteq V \setminus \{u\}$, inducing the undirected graph $G(\mathbf{s}) = (V, \{\{u,v\} : v \in S_u \lor u \in S_v\})$. Each agent minimizes
$$\mathrm{cost}_u(\mathbf{s}) = \alpha |S_u| + \big|V \setminus N_2^{G(\mathbf{s})}(u)\big|,$$
where $\alpha > 0$ is the uniform edge cost and $N_2^G(u)$ is the closed 2-neighborhood of $u$ in $G$. The social cost is $\mathrm{cost}(\mathbf{s}) = \sum_{u \in V} \mathrm{cost}_u(\mathbf{s})$.

| # | Lean Declaration (`Solution.lean`) | Formalized Statement |
|---|---|---|
| 1 | `TwoNMG.star_social_optimum` | For all $0 < \alpha \le n$, the star graph is socially optimal with $\mathrm{cost}(\mathbf{s}^*) = \alpha(n - 1)$. |
| 2 | `TwoNMG.connected_or_empty_of_isPureNE` | Every Pure NE induces either a connected graph or the empty graph. |
| 3 | `TwoNMG.zero_indegree_dist_le_two` | In any connected Pure NE, any two agents with in-degree $0$ lie at hop-distance $\le 2$ (strictly strengthening Lemma 10 of CIAC 2025). |
| 4 | `TwoNMG.polarity_graph_poa_lower_bound` | **Existential Exponential PoA Lower Bound:** For every finite field $K$ with $q = |K| \ge 5$ and every $0 < \alpha \le q - 1$, **there exists** a connected, diameter-2 Pure NE on $n = q^2 + q + 1$ agents with outdegrees satisfying $2|S_u| \le q + 2$ and social cost $\ge \frac{q+1}{2} \cdot \alpha(n - 1)$ — exponentially improving CIAC 2025 Theorems 3 and 17 from $\Omega(\log(n/\alpha))$ to $\Omega(\sqrt{n})$ along $n = q^2 + q + 1$. *(Internally, `TwoNMG/PolarityGraph.lean` constructs this witness as a balanced orientation of the Erdős–Rényi polarity graph $G_q$; the compared statement itself is existential and does not assert graph isomorphism to $G_q$.)* |
| 5 | `TwoNMG.polarity_graph_strict_ne` | **Existential Strict Pure NE Lower Bound:** For every finite field $K$ with $q = |K| \ge 7$ and every $0 < \alpha < q - 1$, **there exists** a connected, diameter-2 **strict** Pure NE (unique best response for every agent, zero tie-breaking dependence) on $n = q^2 + q + 1$ agents with social cost $\ge \frac{q+1}{2} \cdot \alpha(n - 1)$. *(Internally constructed in `TwoNMG/PolarityGraph.lean` via a balanced orientation of $G_q$; the compared statement itself asserts existence with the listed properties and does not assert the outdegree bound or graph identity.)* |
| 6 | `TwoNMG.exists_large_poa_ne_for_all_alpha` | For every fixed $\alpha > 0$ and every $M \in \mathbb{R}$, there exist $n \ge 2$ and a connected diameter-2 strict Pure NE on `Fin n` with $\sqrt{n - 1} / 2 \ge M$ and social cost $\ge \frac{1}{2}\sqrt{n - 1} \cdot \alpha(n - 1)$. |
| 7 | `TwoNMG.diam2_poa_upper_bound` | **Matching Diameter-2 Upper Bound:** Every diameter-2 Pure NE on $n \ge 2$ agents satisfies $\sum_{u} |S_u| \le 3n\sqrt{n(1 + \ln n)}$ and $\mathrm{cost}(\mathbf{s}) \le 6\sqrt{n(1 + \ln n)} \cdot \alpha(n - 1)$. |
| 8 | `TwoNMG.tree_conjecture_upper_bound` | **Tree-Conjecture Upper Bound (CIAC 2025 Section 5):** For all $n \ge 3$ and all $\alpha > (n - 1)/2$, every Pure NE induces either a star graph or the empty graph ($\alpha_{\max}(n) \le (n - 1)/2$ for all $n \ge 3$). |
| 9 | `TwoNMG.tree_conjecture_lower_bound` | **Tree-Conjecture Lower Bound Along $n = 3r + 3$:** For every $r \ge 3$, there exists a connected Pure NE on $n = 3r + 3$ agents at $\alpha = r = (n - 3)/3$ that is neither a star graph nor the empty graph (constructed via an explicit 3-hub bipartite-pair network, establishing $\alpha_{\max}(n) \ge (n - 3)/3$ and hence $\alpha_{\max}(n) = \Theta(n)$ along the infinite subsequence $n \equiv 0 \pmod 3$, $n \ge 12$; lower bounds for $n \not\equiv 0 \pmod 3$ are not formalized here). |

## Repository Structure

- [`Challenge.lean`](Challenge.lean) — Self-contained Mathlib-only specification (zero custom structures/inductives) stating all nine theorems.
- [`Solution.lean`](Solution.lean) — Top-level entry point exporting sorry-free proofs of all nine theorems.
- `TwoNMG/`:
  - [`Defs.lean`](TwoNMG/Defs.lean) — Core definitions (identical to `Challenge.lean`), neighborhood lemmas, and equivalence transport (`mapProfile`).
  - [`Basic.lean`](TwoNMG/Basic.lean) — Proofs of Theorems 1–3 (`star_social_optimum`, `connected_or_empty_of_isPureNE`, `zero_indegree_dist_le_two`).
  - [`BalancedOrientation.lean`](TwoNMG/BalancedOrientation.lean) — Universal balanced orientation theorem (`2 * outdeg u ≤ deg u + 1`) for all finite simple graphs via quadratic imbalance potential minimization and maximal directed-trail reversal.
  - [`PolarityGraph.lean`](TwoNMG/PolarityGraph.lean) — Explicit projective plane `PG(2, K)`, unique polar intersection, line counts, stereographic conic count of isotropic points, Erdős–Rényi polarity graph `G_q`, and proofs of Theorems 4–6.
  - [`Diam2UpperBound.lean`](TwoNMG/Diam2UpperBound.lean) — Minimum-degree neighborhood domination + finite greedy dominating set double-counting proof of Theorem 7.
  - [`TreeThreshold.lean`](TwoNMG/TreeThreshold.lean) — Proofs of Theorems 8–9 for the Tree Conjecture threshold.
- [`PAPER.md`](PAPER.md) — Human-readable mathematical write-up of all proofs.
- [`comparator.json`](comparator.json) & [`formalization.yaml`](formalization.yaml) — Palomar Registry verification and metadata manifests.

## Local Verification

Requirements: Lean 4 `v4.35.0` (installed via `elan`).

```bash
# 1. Fetch prebuilt Mathlib oleans and build all targets
lake exe cache get
lake build

# 2. Local Comparator pre-check
lake comparator --config comparator.json --paranoid
```

All nine compared declarations compile cleanly under Lean `v4.35.0` (`lake build` with 0 errors and 0 warnings), depend strictly on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]` (`#print axioms`), contain 0 `sorry` and 0 `native_decide`, and passed a local pre-submission `lake comparator` check (separate from Palomar's recorded mechanical verification).

## License

Licensed under the Apache License 2.0 ([LICENSE](LICENSE)).
## How to Cite

- **Zenodo DOI (`v1.0.0`):** [`10.5281/zenodo.25176603`](https://doi.org/10.5281/zenodo.25176603) (Concept DOI for all versions: [`10.5281/zenodo.25176602`](https://doi.org/10.5281/zenodo.25176602))
- **Palomar Registry:** [`PALOMAR-2026-12-03-000075-v1`](https://data.palomar-registry.org/entries/PALOMAR-2026-12-03-000075-v1.json)
- **Wolfram MathWorld:** [Two-Neighborhood Maximization Game](https://mathworld.wolfram.com/Two-NeighborhoodMaximizationGame.html)

```bibtex
@software{kumar_2026_two_nmg_poa,
  author       = {Kumar, Saurabh},
  title        = {Sharp Price of Anarchy and Tree-Conjecture Thresholds for the 2-Neighborhood Maximization Game (Lean 4 Formalization)},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {v1.0.0},
  doi          = {10.5281/zenodo.25176603},
  url          = {https://doi.org/10.5281/zenodo.25176603}
}
```
