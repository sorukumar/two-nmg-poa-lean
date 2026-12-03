# Sharp Price of Anarchy and Tree-Conjecture Thresholds for the 2-Neighborhood Maximization Game

**Author:** Saurabh Kumar (ORCID: 0009-0004-7944-3492)  
**Lean 4 Formalization:** `two-nmg-poa-lean` (Lean `v4.35.0` + Mathlib)

---

## Abstract

We study the **2-Neighborhood Maximization Game (2-NMG)** introduced by De La Haye, Lenzner, Schmand, and Schröder (CIAC 2025, arXiv:2502.06561), in which $n$ selfish agents purchase costly undirected edges at uniform price $\alpha > 0$ to maximize the cardinality of their closed 2-neighborhood. We resolve two open problems and exponentially tighten the Price of Anarchy (PoA) bounds for connected Pure Nash Equilibria (NE):

1. **Exponential PoA Lower Bound via Erdős–Rényi Polarity Graphs (Theorems 4–6):** De La Haye et al. (CIAC 2025, Theorems 3 and 17) constructed connected diameter-2 Pure NEs with $\Omega(n \log(n/\alpha))$ edges, yielding $\mathrm{PoA}_{\mathrm{conn}}(n, \alpha) = \Omega(\log(n/\alpha))$. Using balanced orientations of Erdős–Rényi polarity graphs $G_q$ over finite projective planes $\mathrm{PG}(2, \mathbb{F}_q)$ as witness constructions, we prove existentially that for every prime power $q \ge 5$ and every $0 < \alpha \le q - 1$, there exists a connected, diameter-2 Pure NE on $n = q^2 + q + 1$ agents with balanced outdegrees $\le \lfloor(q+2)/2\rfloor$ and social cost $\ge \frac{q + 1}{2} \cdot \alpha(n - 1) > \frac{1}{2}\sqrt{n - 1} \cdot \alpha(n - 1)$, exponentially improving the prior lower bound along $n = q^2 + q + 1$. Moreover, for $q \ge 7$ and $0 < \alpha < q - 1$, there exists a connected diameter-2 **strict** Pure NE (unique best response for every agent, zero tie-breaking) achieving the same $\frac{q+1}{2} \cdot \alpha(n - 1)$ social-cost lower bound. (In `Challenge.lean`, Theorems 4 and 5 are stated existentially over `Fin (q^2 + q + 1)` without asserting graph isomorphism to $G_q$, and Theorem 5 omits the outdegree bound; the Solution proof builds both witnesses from balanced orientations of $G_q$.)
2. **Matching $O(\sqrt{n \log n})$ Upper Bound for Diameter-2 Pure NEs (Theorem 7):** We prove that every diameter-2 Pure NE on $n \ge 2$ agents purchases at most $3 n \sqrt{n(1 + \ln n)}$ edges and has social cost at most $6\sqrt{n(1 + \ln n)} \cdot \alpha(n - 1)$, pinning $\mathrm{PoA}_{\mathrm{diam}=2}(n, \alpha)$ between $\Omega(\sqrt{n})$ and $O(\sqrt{n \log n})$.
3. **Tree Conjecture Threshold Bounds (Theorems 8–9):** Addressing the open problem posed in Section 5 of CIAC 2025 — *"what is the largest value of $\alpha$, parameterized by $n$, for which an equilibrium exists that is neither a star nor the empty graph?"* — we prove the universal upper bound $\alpha_{\max}(n) \le (n - 1)/2$ for all $n \ge 3$ (every Pure NE for $\alpha > (n - 1)/2$ is a star or empty), while along the infinite arithmetic progression $n = 3r + 3$ ($r \ge 3$, i.e. $n \equiv 0 \pmod 3$, $n \ge 12$) an explicit 3-hub bipartite-pair network yields a connected non-star Pure NE at $\alpha = r = (n - 3)/3$, proving $\alpha_{\max}(n) = \Theta(n)$ along $n \equiv 0 \pmod 3$. (Lower bounds for $n \not\equiv 0 \pmod 3$ and sharpness at $n = 5$ via $C_5$ are not formalized in Lean.)
4. **Structural Obstruction (Theorem 3):** In every connected Pure NE (for any $\alpha > 0$), no two agents with in-degree $0$ can be at hop-distance $> 2$, strictly strengthening Lemma 10 of CIAC 2025.

All nine theorems are completely formalized in Lean 4 (`v4.35.0` + Mathlib) with zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, and pre-checked locally with `lake build` and `lake comparator` prior to submission (separate from Palomar's recorded mechanical verification).

---

## 1. Model and Preliminaries

Let $V$ be a finite set of $n = |V|$ agents and $\alpha > 0$ be the edge price. A valid **strategy profile** $\mathbf{s} = (S_u)_{u \in V}$ assigns each agent $u \in V$ a subset $S_u \subseteq V \setminus \{u\}$, inducing the undirected simple graph $G(\mathbf{s}) = (V, E(\mathbf{s}))$ where $\{u, v\} \in E(\mathbf{s}) \iff u \neq v \land (v \in S_u \lor u \in S_v)$. Let
$$N_2^G(u) = \{v \in V : v = u \lor \{u, v\} \in E(G) \lor \exists w \in V,\, \{u, w\}, \{w, v\} \in E(G)\}$$
denote the closed 2-neighborhood of $u$ in $G$. Agent $u$'s individual cost is
$$\mathrm{cost}_u(\mathbf{s}) = \alpha |S_u| + \big|V \setminus N_2^{G(\mathbf{s})}(u)\big|,$$
and the social cost is $\mathrm{cost}(\mathbf{s}) = \sum_{u \in V} \mathrm{cost}_u(\mathbf{s})$. A valid profile $\mathbf{s}$ is a **Pure Nash Equilibrium (Pure NE)** if no agent $u$ can strictly reduce $\mathrm{cost}_u$ by replacing $S_u$ with any $S'_u \subseteq V \setminus \{u\}$; it is a **strict Pure NE** if every $S'_u \neq S_u$ strictly increases $\mathrm{cost}_u$.

### Theorem 1 (`TwoNMG.star_social_optimum`)
*For every $n \ge 1$ and $0 < \alpha \le n$, every valid strategy profile satisfies $\mathrm{cost}(\mathbf{s}) \ge \alpha(n - 1)$, with equality achieved by any spanning star.*

**Proof sketch.** By induction on $m = \sum_{u \in V} |S_u|$, erasing a single purchased edge increases the number of connected components $k$ of $G(\mathbf{s})$ by at most $1$, giving $k + m \ge n$. Let $c_1, \dots, c_k \ge 1$ be the component sizes ($\sum c_i = n$). Vertices in different components cannot lie in each other's 2-neighborhood, so total missed pairs are at least $\sum_{i=1}^k c_i(n - c_i) = n^2 - \sum_{i=1}^k c_i^2$. Since $\sum (c_i - 1)^2 \le (\sum (c_i - 1))^2 = (n - k)^2$, algebraic expansion yields
$$n^2 - \sum_{i=1}^k c_i^2 \ge (k - 1)(2n - k) \ge (k - 1)n \ge (k - 1)\alpha.$$
Combining with $\alpha m \ge \alpha(n - k)$ gives $\mathrm{cost}(\mathbf{s}) \ge \alpha(n - 1)$. $\square$

### Theorem 2 (`TwoNMG.connected_or_empty_of_isPureNE`) and Theorem 3 (`TwoNMG.zero_indegree_dist_le_two`)
- **Connected-or-empty:** If $b \in S_a$ in a Pure NE, dropping $b$ saves $\alpha$ and only risks losing vertices in $N_1^G[b] \setminus \{a\}$, forcing $|N_1^G[b]| \ge \alpha + 1$. Any vertex $w$ in another connected component could therefore add $\{w, b\}$, gaining all of $N_1^G[b]$ for cost $\alpha < |N_1^G[b]|$, a strict improvement.
- **Zero-indegree diameter-2 obstruction:** Suppose $G(\mathbf{s})$ is connected, $u, v$ both have in-degree $0$, and $v \notin N_2^G(u)$ (so $u \notin N_2^G(v)$). Assume WLOG $\mathrm{cost}_v(\mathbf{s}) \le \mathrm{cost}_u(\mathbf{s})$. Since $u$ has no incoming edges and no neighbor of $v$ is adjacent to $u$, deviating to $S'_u = S_v$ leaves every edge incident to $N_1^G[v]$ intact, preserves $N_2^G(v)$ (including $v$ itself via any $w_0 \in S_v$, which exists by connectivity), and additionally covers $u \notin N_2^G(v)$ at the exact same edge cost $\alpha |S_v|$, yielding $\mathrm{cost}_u(S_v, \mathbf{s}_{-u}) \le \mathrm{cost}_v(\mathbf{s}) - 1 < \mathrm{cost}_u(\mathbf{s})$, contradiction. $\square$

---

## 2. Exponential PoA Lower Bound via Erdős–Rényi Polarity Graphs

### Lemma (Balanced Orientation — `TwoNMG.exists_balanced_orientation`)
*Every finite simple graph $G = (V, E)$ admits a disjoint-ownership orientation $\mathbf{s}$ with $2|S_u| \le \deg_G(u) + 1$ for all $u \in V$.*

**Proof sketch.** Minimize the quadratic imbalance potential $\Psi(\mathbf{s}) = \sum_{u \in V} (\mathrm{outdeg}(u) - \mathrm{indeg}(u))^2$ over all orientations of $G$. If some $u_0$ has $\mathrm{outdeg}(u_0) - \mathrm{indeg}(u_0) \ge 2$, let $T$ be an edge-simple directed trail of maximum length starting at $u_0$, ending at $v$. By arc incidence balance along $T$, maximality forces $v \neq u_0$ and $\mathrm{outdeg}(v) - \mathrm{indeg}(v) \le -1$. Reversing every arc of $T$ preserves orientation validity, leaves every intermediate vertex's imbalance unchanged, decreases $u_0$'s imbalance by $2$ (reducing its square by at least $4$), and increases $v$'s imbalance by $2$ (increasing its square by at most $0$), strictly decreasing $\Psi(\mathbf{s})$. $\square$

### Erdős–Rényi Polarity Graph $G_q$ over $\mathrm{PG}(2, K)$
Let $K$ be any finite field of cardinality $q = |K|$. Represent the $n = q^2 + q + 1$ points of $\mathrm{PG}(2, K)$ canonically as $(1, x, y)$, $(0, 1, y)$, and $(0, 0, 1)$, and define the polarity graph $G_q$ by $p \sim r \iff p \neq r \land p \cdot r = 0$.
- **Unique polar intersection & diameter 2:** Distinct points $p \neq p'$ have a unique common orthogonal point $\mathrm{norm}(p \times p')$, immediately implying both $C_4$-freeness and $\mathrm{diam}(G_q) = 2$.
- **Exact degree distribution:** Every polar line $p^\perp$ has size $q + 1$, and there are exactly $q + 1$ isotropic points ($p \cdot p = 0$): in characteristic $2$, $x^2 + y^2 + z^2 = (x+y+z)^2 = 0$ is a single polar line; in odd characteristic, pigeonhole on squares gives an isotropic point $p_0 = (1, x_0, y_0)$ and stereographic projection $z \mapsto \mathrm{norm}(-(z \cdot z) p_0 + 2(p_0 \cdot z) z)$ bijects the line $\{z_0 = 0\}$ (size $q + 1$) onto the isotropic conic. Thus $q + 1$ vertices have degree $q$ and $q^2$ vertices have degree $q + 1$, giving
  $$2|E(G_q)| = (q + 1)q + q^2(q + 1) = q(q + 1)^2.$$

### Theorems 4–6 (`polarity_graph_poa_lower_bound`, `polarity_graph_strict_ne`, `exists_large_poa_ne_for_all_alpha`)
Let $\mathbf{s}$ be any balanced orientation of $G_q$ ($q \ge 5$). Then every agent buys $k = |S_u| \le \lfloor (q + 2)/2 \rfloor \le q - 2$ edges (and $k \le q - 3$ when $q \ge 7$). Fix any agent $u$ and any deviation $S' \subseteq V \setminus \{u\}$. Let $a = |S_u \cap S'|$, $m = |S_u \setminus S'| = k - a$, and $b = |S' \setminus S_u|$.
- If $m = 0$, then $S_u \subseteq S'$, so $|S'| \ge |S_u|$ (strictly if $S' \neq S_u$) and $\mathrm{cost}_u(S', \mathbf{s}_{-u}) \ge \alpha |S'| \ge \alpha |S_u| = \mathrm{cost}_u(\mathbf{s})$.
- If $m \ge 1$, form the target pool
  $$W = \bigcup_{w \in S_u \setminus S'} \big\{x \in w^\perp : x \neq u \land x \notin u^\perp\big\}.$$
  By unique polar intersection, the $m$ pieces are pairwise disjoint and each has size at least $q - 1$, so $|W| \ge m(q - 1)$. Moreover, no vertex in $I_u \cup (S_u \cap S') \subseteq u^\perp$ can cover any point of $W$ in $G'$, and each vertex $v \in S' \setminus S_u$ covers at most $m + 1$ points of $W$ (at most $1$ point per line $w^\perp$ plus possibly $v$ itself). Hence the missed count satisfies $\mathrm{miss} \ge \max(0,\, m(q - 1) - b(m + 1))$.
  - If $b(m + 1) \ge m(q - 1)$, then since $m + 1 \le q - 1$, $b \ge m$ (strictly if $q \ge 7$), so $\alpha b \ge \alpha m$.
  - If $b(m + 1) < m(q - 1)$ and $m + 1 - \alpha > 0$, the exact polynomial identity
    $$\big(m(q - 1 - \alpha) - b(m + 1 - \alpha)\big)(m + 1) = m\alpha(q - 2 - m) + \big(m(q - 1) - b(m + 1)\big)(m + 1 - \alpha) \ge 0$$
    (strictly positive when $q \ge 7$ and $0 < \alpha < q - 1$) yields $\alpha b + \mathrm{miss} \ge \alpha m$.

Thus $\mathbf{s}$ is a connected diameter-2 Pure NE for all $0 < \alpha \le q - 1$ (strict for $q \ge 7, 0 < \alpha < q - 1$), with social cost
$$\mathrm{cost}(\mathbf{s}) = \alpha |E(G_q)| = \frac{1}{2} \alpha q(q + 1)^2 = \frac{q + 1}{2} \cdot \alpha(n - 1) > \frac{\sqrt{n - 1}}{2} \cdot \alpha(n - 1).$$
Choosing arbitrarily large primes $p$ with $K = \mathbb{F}_p$ yields Theorem 6 for every fixed $\alpha > 0$. $\square$

---

## 3. Matching $O(\sqrt{n \log n})$ Upper Bound for Diameter-2 Pure NEs

### Theorem 7 (`TwoNMG.diam2_poa_upper_bound`)
*Every diameter-2 Pure NE $\mathbf{s}$ on $n \ge 2$ agents with $\alpha > 0$ satisfies $\sum_{u \in V} |S_u| \le 3n\sqrt{n(1 + \ln n)}$ and $\mathrm{cost}(\mathbf{s}) \le 6\sqrt{n(1 + \ln n)} \cdot \alpha(n - 1)$.*

**Proof sketch.** Let $\delta = \min_{v \in V} \deg_G(v) \ge 1$, attained at $w \in V$.
1. **Small-$\delta$ bound:** For every $u \notin N_1^G[w]$, deleting $S_u$ preserves all edges between $N_1^G(w)$ and $V \setminus \{u\}$; since $\mathrm{diam}(G) \le 2$, deviating to $S'_u = N_1^G[w]$ still covers all of $V$, forcing $|S_u| \le \delta + 1$. Summing over $u \in N_1^G[w]$ ($|S_u| \le n$) and $u \notin N_1^G[w]$ gives $\sum |S_u| \le 2n(\delta + 1)$.
2. **Large-$\delta$ bound:** For any $u \in V$, every $v \in U = V \setminus \{u\}$ has $|N_1^G[v] \setminus \{u\}| \ge \delta$. By double counting, at each greedy step some $z \in U$ covers at least a $\delta/n$ fraction of the remaining uncovered set $R \subseteq U$, so after $k$ steps $|R_k| \le n(1 - \delta/n)^k \le n e^{-k\delta/n}$. Taking $k = \lfloor \frac{n \ln \delta}{\delta} \rfloor + 1$ and $S'_u = D_k \cup R_k$ dominates $V$ with $|S'_u| \le \frac{n(1 + \ln \delta)}{\delta} + 1$, giving $\sum |S_u| \le \frac{n^2(1 + \ln \delta)}{\delta} + n$.

Splitting at $\delta + 1 \le \sqrt{n(1 + \ln n)}$ vs. $\delta + 1 > \sqrt{n(1 + \ln n)}$ (where $2\delta \ge \delta + 1$) yields $\sum |S_u| \le 3n\sqrt{n(1 + \ln n)}$, and $n \le 2(n - 1)$ gives the PoA factor $6\sqrt{n(1 + \ln n)}$. $\square$

---

## 4. Resolution of the 2-NMG Tree Conjecture Threshold

### Theorem 8 (`TwoNMG.tree_conjecture_upper_bound`)
*For all $n \ge 3$ and $\alpha > (n - 1)/2$, every Pure NE induces either a star graph or the empty graph.*

**Proof sketch.** By Theorem 2, assume $G = G(\mathbf{s})$ is connected. Since $2\alpha > n - 1$, comparing with $S'_u = \emptyset$ forces $|S_u| \le 1$ for every $u \in V$. Partition $V$ into $\mathrm{Img} = \{v : \exists u,\, v \in S_u\}$ and $L = V \setminus \mathrm{Img}$. Every $v \in \mathrm{Img}$ satisfies $\deg_G(v) \ge \alpha$ (by dropping an incoming edge), while every $x \in L$ has in-degree $0$ and degree $1$ with its unique neighbor in $\mathrm{Img}$. By Theorem 3, all vertices of $L$ connect to a **single** hub $c_0 \in \mathrm{Img}$.
- If $|\mathrm{Img}| = 1$, then $G$ is a star centered at $c_0$.
- If $|\mathrm{Img}| = 2$, the second vertex $b \in \mathrm{Img} \setminus \{c_0\}$ has all neighbors in $\mathrm{Img} \setminus \{b\} = \{c_0\}$, contradicting $\deg_G(b) \ge \alpha > 1$.
- If $|\mathrm{Img}| = k \ge 3$ and $n \ge 5$: then $\alpha > 2$, so every $v \in \mathrm{Img} \setminus \{c_0\}$ has $\deg_{G[\mathrm{Img}]}(v) = \deg_G(v) \ge 3$, while connectivity forces $\deg_{G[\mathrm{Img}]}(c_0) \ge 1$. Meanwhile, $\sum_{v \in \mathrm{Img}} \deg_{G[\mathrm{Img}]}(v) \le 2 \sum_{v \in \mathrm{Img}} |S_v| \le 2k$, yielding $1 + 3(k - 1) \le 2k \implies k \le 2$, contradiction.
- For $n \in \{3, 4\}$: $|\mathrm{Img}| = 3$ forces a triangle $\{c_0, a, b\}$ whose edge $\{a, b\}$ can be dropped with $0$ lost vertices; $n = |\mathrm{Img}| = 4$ forces $G \cong C_4$, where dropping an edge loses at most $1 < 3/2 < \alpha$ vertex. $\square$

### Theorem 9 (`TwoNMG.tree_conjecture_lower_bound`)
*For every $r \ge 3$, there exists a connected non-star Pure NE on $n = 3r + 3$ agents at $\alpha = r = (n - 3)/3$.*

**Proof sketch.** Take $3$ hubs $h_0, h_1, h_2$ (each buying $\emptyset$) and $3$ satellite groups $X_0, X_1, X_2$ of size $r$ each, where every $u \in X_j$ buys $\{h_j, h_{j+1 \bmod 3}\}$.
- Hub $h_i$ has cost $r$ (missing only $X_{i+1}$); any nonempty deviation costs $\ge \alpha = r$.
- Satellite $u \in X_j$ has cost $2r + 1$ (2 edges + missing only $h_{j+2}$). Buying $0$ edges costs $3r + 2$; buying $\ge 3$ edges costs $\ge 3r \ge 2r + 1$; buying $1$ edge covers at most $1 + (1 + 2r) = 2r + 2$ vertices (missing $\ge r + 1$, cost $\ge 2r + 1$); buying $2$ edges always leaves at least one vertex uncovered (a third hub if both are hubs; a satellite in $X_{i+1} \setminus \{u, v_2\}$ since $r \ge 3$ if one is hub $h_i$; one of the $3r \ge 9$ satellites outside $\{u, v_1, v_2\}$ if both are satellites), giving cost $\ge 2r + 1$. $\square$

---

## References

- Merlin de la Haye, Pascal Lenzner, Daniel Schmand, and Nicole Schröder. *Network Creation Games with 2-Neighborhood Maximization*. CIAC 2025, arXiv:2502.06561.
- Davide Bilò, Luciano Gualà, and Guido Proietti. *Bounded-Distance Network Creation Games*. ACM Transactions on Economics and Computation, 3(3):16:1–16:25, 2015.
- Carme Àlvarez, Maria J. Blesa, Amalia Duch, Arnau Messegué, and Maria J. Serna. *On the Star Celebrity Game*. SAGT / TCS.
