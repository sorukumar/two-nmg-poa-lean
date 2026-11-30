# Sharp Price of Anarchy and Tree-Conjecture Thresholds for the 2-Neighborhood Maximization Game (Lean 4)

A complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization proving sharp Price of Anarchy (PoA) bounds and resolving the Tree-Conjecture threshold for the **2-Neighborhood Maximization Game (2-NMG)** introduced by De La Haye, Lenzner, Schmand, and Schröder ([CIAC 2025, arXiv:2502.06561](https://arxiv.org/abs/2502.06561)).

## Summary of Main Results

In the 2-NMG, $n$ selfish agents $V$ choose edge-buying strategies $S_u \subseteq V \setminus \{u\}$, inducing the undirected graph $G(\mathbf{s}) = (V, \{\{u,v\} : v \in S_u \lor u \in S_v\})$. Each agent minimizes
$$\mathrm{cost}_u(\mathbf{s}) = \alpha |S_u| + \big|V \setminus N_2^{G(\mathbf{s})}(u)\big|,$$
where $\alpha > 0$ is the uniform edge cost and $N_2^G(u)$ is the closed 2-neighborhood of $u$ in $G$. The social cost is $\mathrm{cost}(\mathbf{s}) = \sum_{u \in V} \mathrm{cost}_u(\mathbf{s})$.

| # | Lean Declaration (`Solution.lean`) | Mathematical Result |
|---|---|---|
| 1 | `TwoNMG.star_social_optimum` | For all $0 < \alpha \le n$, the star graph is socially optimal with $\mathrm{cost}(\mathbf{s}^*) = \alpha(n - 1)$. |
| 2 | `TwoNMG.connected_or_empty_of_isPureNE` | Every Pure NE induces either a connected graph or the empty graph. |
| 3 | `TwoNMG.zero_indegree_dist_le_two` | In any connected Pure NE, any two agents with in-degree $0$ lie at hop-distance $\le 2$ (strictly strengthening Lemma 10 of CIAC 2025). |
| 4 | `TwoNMG.polarity_graph_poa_lower_bound` | **Exponential PoA Lower Bound:** For every finite field $K$ with $q = |K| \ge 5$ and every $0 < \alpha \le q - 1$, a balanced orientation of the Erdős–Rényi polarity graph $G_q$ on $n = q^2 + q + 1$ agents is a connected, diameter-2 Pure NE with balanced outdegrees $\le \lfloor(q+2)/2\rfloor$ and $\mathrm{PoA} \ge (q+1)/2 > \frac{1}{2}\sqrt{n-1}$ — exponentially improving CIAC 2025 Theorems 3 and 17 from $\Omega(\log(n/\alpha))$ to $\Omega(\sqrt{n})$. |
| 5 | `TwoNMG.polarity_graph_strict_ne` | For $q = |K| \ge 7$ and $0 < \alpha < q - 1$, the same polarity-graph equilibrium is a **strict** Pure NE (unique best response for every agent, zero tie-breaking dependence). |
| 6 | `TwoNMG.exists_large_poa_ne_for_all_alpha` | For every fixed $\alpha > 0$ and every $M \in \mathbb{R}$, there exists a connected diameter-2 strict Pure NE on $n \ge 2$ agents achieving $\mathrm{PoA} \ge \frac{1}{2}\sqrt{n-1} \ge M$. |
| 7 | `TwoNMG.diam2_poa_upper_bound` | **Matching Diameter-2 Upper Bound:** Every diameter-2 Pure NE on $n \ge 2$ agents satisfies $\sum_{u} |S_u| \le 3n\sqrt{n(1 + \ln n)}$ and $\mathrm{cost}(\mathbf{s}) \le 6\sqrt{n(1 + \ln n)} \cdot \alpha(n - 1)$. |
| 8 | `TwoNMG.tree_conjecture_upper_bound` | **Tree-Conjecture Upper Bound (CIAC 2025 Section 5):** For all $n \ge 3$ and all $\alpha > (n - 1)/2$, every Pure NE induces either a star graph or the empty graph (sharp at $n = 5$ via $C_5$ at $\alpha = 2$). |
| 9 | `TwoNMG.tree_conjecture_lower_bound` | **Tree-Conjecture Lower Bound:** For every $r \ge 3$, an explicit 3-hub bipartite-pair network on $n = 3r + 3$ agents is a connected non-star Pure NE at $\alpha = r = (n - 3)/3$, pinning $\alpha_{\max}(n) = \Theta(n)$. |

## Repository Structure

- [`Challenge.lean`](Challenge.lean) — Self-contained Mathlib-only specification (219 lines, 11.2 KiB, zero custom structures/inductives) stating all nine theorems.
- [`Solution.lean`](Solution.lean) — Top-level entry point exporting sorry-free proofs of all nine theorems.
- `TwoNMG/`:
  - [`Defs.lean`](TwoNMG/Defs.lean) — Core definitions (identical to `Challenge.lean`), neighborhood lemmas, and equivalence transport (`mapProfile`).
  - [`Basic.lean`](TwoNMG/Basic.lean) — Proofs of Theorems 1–3 (`star_social_optimum`, `connected_or_empty_of_isPureNE`, `zero_indegree_dist_le_two`).
  - [`BalancedOrientation.lean`](TwoNMG/BalancedOrientation.lean) — Universal balanced orientation theorem (`2 * outdeg u ≤ deg u + 1`) for all finite simple graphs via quadratic imbalance potential minimization and maximal directed-trail reversal.
  - [`PolarityGraph.lean`](TwoNMG/PolarityGraph.lean) — Explicit projective plane `PG(2, K)`, unique polar intersection, line counts, stereographic conic count of isotropic points, Erdős–Rényi polarity graph `G_q`, and proofs of Theorems 4–6.
  - [`Diam2UpperBound.lean`](TwoNMG/Diam2UpperBound.lean) — Minimum-degree neighborhood domination + finite greedy dominating set double-counting proof of Theorem 7.
  - [`TreeThreshold.lean`](TwoNMG/TreeThreshold.lean) — Proofs of Theorems 8–9 resolving the Tree Conjecture threshold.
- [`PAPER.md`](PAPER.md) — Human-readable mathematical write-up of all proofs.
- [`comparator.json`](comparator.json) & [`formalization.yaml`](formalization.yaml) — Palomar Registry verification and metadata manifests.

## Verification

Requirements: Lean 4 `v4.35.0` (installed via `elan`).

```bash
# 1. Fetch prebuilt Mathlib oleans and build all targets
lake exe cache get
lake build

# 2. Verify all 9 theorems across 6 independent kernels (Palomar Comparator)
lake comparator --config comparator.json --paranoid
```

All nine declarations depend strictly on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`, 0 `native_decide`, and 0 build warnings, and pass all six independent kernels (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).

## License

Licensed under the Apache License 2.0 ([LICENSE](LICENSE)).
