# Resolution of Conjecture 8.4 (`Ct3r2`) for Complete Simple Games with $t = 3$ Types and $r = 2$ Shift-Minimal Winning Coalitions (ARXC-30163)

## Problem Statement

We formalize and prove **Conjecture 8.4 (`Ct3r2`)** from Freixas, Freixas, and Kurz, *"Characterization of threshold functions: state of the art, some new contributions and open problems"* ([arXiv:1603.00329v2](https://arxiv.org/abs/1603.00329v2), Section 8):

Consider any complete simple game with $t = 3$ equivalence classes of players of sizes $n = (n_1, n_2, n_3) \in \mathbb{N}_{>0}^3$ and $r = 2$ shift-minimal winning coalitional vectors $m_1, m_2 \in \Lambda(n)$ satisfying the Carreras–Freixas invariants (`ValidT3R2 n m1 m2`):

1. **Part 1 (`conjecture_8_4_part1`)**:
   $$\text{Weighted}(n, m_1, m_2) \iff \text{PlayerTradeRobust}(n, m_1, m_2, 3)$$
2. **Part 2 (`conjecture_8_4_part2`)**:
   $$\bigl(\text{PlayerTradeRobust}(n, m_1, m_2, 2) \land \neg\text{PlayerTradeRobust}(n, m_1, m_2, 3)\bigr) \iff \bigl(\text{InFamily1}(n, m_1, m_2) \lor \text{InFamily2}(n, m_1, m_2)\bigr)$$

Here `InFamily1` and `InFamily2` are the two canonical 4-parameter and 3-parameter families:
- **`InFamily1`** ($l, k_1, k_2, k_3 \in \mathbb{N}$):
  $$n = (3 + k_1 + 2l,\; 3 + k_2,\; 5 + k_3 + 2l), \quad m_1 = (n_1 - (l + 1),\; n_2 - 1,\; n_3 - (l + 2)), \quad m_2 = (n_1 - 2(l + 1),\; n_2 - 1,\; n_3)$$
- **`InFamily2`** ($l, k_1, k_2 \in \mathbb{N}$):
  $$n = (3 + k_1 + 2l,\; 3 + k_2,\; 5 + 2l), \quad m_1 = (l + 1,\; 1,\; l + 2), \quad m_2 = (0,\; 1,\; 2(l + 2))$$

Every member of `InFamily1` and `InFamily2` is $2$-trade robust (`family1_2TR`, `family2_2TR`) yet admits an explicit $3$-trade certificate (`[m1, m1, m1] -> [y1, y2, y3]`) violating $3$-trade robustness (`family1_not_3TR`, `family2_not_3TR`).

---

## Proof Architecture (`ARXC30163Conjecture84.lean`)

The formalization is completely standalone (**zero external imports** — no Mathlib, Lean 4.36.0 core only) and proves both parts constructively by an exact **4-Sign-Case 2D-Slice Classification** on the partial-sum lattice $p(x) = (x_1, x_1 + x_2, x_1 + x_2 + x_3)$:

1. **Equivalence & Basis Reduction**:
   - `playerTradeRobust_iff_vectorTradeRobust`: player-level $k$-trade robustness equals vector-level $k$-trade robustness on $\Lambda(n)$.
   - `vectorTradeRobust2_iff_no2PsumObs`: $2$-trade robustness holds iff no pair of maximal losing vectors in `candYmax n m1 m2` ($\le 9$ canonical upper-bounded vectors `candYij n m1 m2 i j`) $P$-sum dominates $\{2m_1, m_1 + m_2, 2m_2\}$.
   - Exact $2$-dimensional integer feasibility-or-obstruction theorem (`feas_2d_pos_or_obs` and `feas_2d_pos_nonneg_or_obs`), providing constructive rational witnesses when feasible or single/pair sign-obstructions otherwise.

2. **Four-Case Sign Exhaustion (`classification_2TR`)**:
   Under `ValidT3R2 n m1 m2`, partial-sum ordering gives $p_1(m_2) \le p_1(m_1)$ (and $p_2(m_2) < p_2(m_1)$ when equality holds), partitioning all instances into four cases using `(p2 m2 vs p2 m1)` and `(p3 m2 vs p3 m1)`:
   - **Case 1 (`case1_weighted`)**: $p_2(m_2) > p_2(m_1),\, p_3(m_2) > p_3(m_1) \implies$ `Weighted`.
   - **Case 2b (`case2b_weighted`)**: $p_2(m_2) > p_2(m_1),\, p_3(m_2) = p_3(m_1) \implies$ `Weighted`.
   - **Case 2c (`case2c_weighted`)**: $p_2(m_2) > p_2(m_1),\, p_3(m_2) < p_3(m_1) \implies$ `Weighted`.
   - **Case 2a (`case2a_classification`)**: $p_2(m_2) \le p_2(m_1)$ (hence $p_3(m_1) < p_3(m_2)$ by incomparability):
     - Branch A ($p_1(m_1) = p_1(m_2)$, `case2a_branchA`): always `Weighted`.
     - Branch B ($p_1(m_2) < p_1(m_1)$): `feas_2d_pos_or_obs` on the 5-element slice basis `S = [(0,0), (1,1), (2,2), (0,2), (1,2)]` resolves all single obstructions (`case2a_single_22` produces the unique exceptional cases `InFamily1 ∨ InFamily2` in subcase `(2,2)`) and all 25 pair obstructions via lex slice refinements (`slice_lex_u1_eps`, `slice_lex_u2_eps`, `slice_lex_u3_eps`), 8 impossible pair eliminations (`case2a_pair_{00,02,22}_imposs` using `hcross`), and explicit $2$-Psum contradiction witnesses.

3. **Conclusion (`conjecture_8_4_complete`)**:
   Combines `classification_2TR` with `weighted_implies_playerTradeRobust`, `playerTradeRobust_mono`, `family1_2TR`, `family2_2TR`, `family1_not_3TR`, and `family2_not_3TR`, using only the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

---

## Independent Computational Cross-Checks (`verify_conjecture84.py`)

Pure standard-library exact rational Fourier–Motzkin elimination (`fractions.Fraction`) and integer $k$-trade checks (`trace_report.json`):
- **Exhaustive verification (`N ≤ 13`)**: **136,962** `ValidT3R2` instances checked, **0 mismatches** between exact weightedness, 3-trade robustness, 2-trade robustness, and `InFamily1 ∪ InFamily2`.
- **Canonical exception counts (`N = 10..17`)**: exact counts `0, 2, 5, 9, 14, 22, 32, 44` (**128** instances), each with `ValidT3R2`, 2-trade robustness, and explicit 3-trade losing certificate `[m1, m1, m1] -> [y1, y2, y3]` verified.
- **Adversarial & boundary stress tests**: **17** boundary cases (minimal and shifted `InFamily1`/`InFamily2`, tight $\pm 1$ perturbations, hard `Case 2a` `hcross` boundary `n=(6,5,5)`, sign-case representatives) all verified with exact integer weights on full boxes.
