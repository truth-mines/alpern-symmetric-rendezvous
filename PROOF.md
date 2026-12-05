# Proof Architecture: Alpern's Symmetric Rendezvous Value on the Line

This document outlines the mathematical argument and Lean 4.35.0 module structure proving

$$\frac{4199}{1000} \le R_U \le R^s \le \frac{425452}{100000}$$

with zero `sorry`, zero `native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Continuous-time formulation (`ChallengeDefs.lean`, `Defs.lean`)

- **Pure strategies (`PureStrategy`).** A pure strategy is a 1-Lipschitz trajectory $s : \mathbb{R}_{\ge 0} \to \mathbb{R}$ with $s(0) = 0$, representing displacement in the player's local forward direction. `PureStrategy` carries the topology of pointwise convergence (`TopologicalSpace.induced PureStrategy.pos inferInstance`) and its Borel $\sigma$-algebra (`borel PureStrategy`).
- **Second-countability and joint continuity (`Defs.lean`).** Restriction to nonnegative rationals `restrictRat` is an inducing map (`isInducing_restrictRat`), proving `SecondCountableTopology PureStrategy`, and `continuous_eval_prod` confirms that pointwise convergence coincides with uniform convergence on compact sets on this 1-Lipschitz family.
- **Meeting times and values (`ChallengeDefs.lean`, `Defs.lean`).** For signs $\delta_1, \delta_2 \in \{\pm 1\}$,
  $$t^{\delta_1, \delta_2}(s_1, s_2) = \inf \{ t \ge 0 : \delta_1 s_1(t) = 2 + \delta_2 s_2(t) \} \in [0, \infty]$$
  is lower semicontinuous and Borel measurable on `PureStrategy × PureStrategy` (`isClosed_orientedMeetingTime_le`, `measurable_orientedMeetingTime`). Averaging over the four equally likely orientations $(\delta_1, \delta_2) \in \{\pm 1\}^2$ gives `symmMeetingTime`, and averaging over the two directed-line placements $(\delta_1, \delta_2) = (1, 1)$ and $(-1, -1)$ gives `dirMeetingTime`. Taking the infimum of the double Lebesgue integral over all Borel probability measures `MixedStrategy` defines `symmetricRendezvousValue` ($R^s$) and `directedRendezvousValue` ($R_U$).
- **$R_U \le R^s$ (`directedRendezvousValue_le_symmetricRendezvousValue`).** Given any mixed strategy $x$, randomly flipping direction with probability $1/2$ yields `symmetrizeMixed x`, whose directed-line expected meeting time equals `symmExpectedTime x` (`dirExpectedTime_symmetrizeMixed`), immediately implying $R_U \le R^s$.
- **Grid strategies (`GridSeq`, `gridToPure`).** Binary sequences $g : \mathbb{N} \to \mathrm{Bool}$ encode unit-speed piecewise-linear integer-turn trajectories. `gridToPure` is continuous and Borel measurable, and `orientedMeetingTime_gridToPure_le_nat` proves that two grid strategies meet by integer time $N$ if and only if they meet at some integer $k \le N$.

## 2. Directed-line grid domination (`GridDomination.lean`)

Following Han, Du, Vera, and Zuluaga (*Operations Research* 56(3), 2008, Theorem 1), we establish the directed-line case needed for $R_U$:

- For any $s \in \mathrm{PureStrategy}$, define the diagonal coordinates
  $$u(t) = \frac{t + s(t)}{2}, \qquad v(t) = \frac{t - s(t)}{2}.$$
  Both are continuous, nonnegative, and nondecreasing with $u(t) + v(t) = t$.
- Define $\mathrm{diagA}(s, k) = \sup \{ \lfloor u(t) \rfloor : \lfloor u(t) \rfloor + \lfloor v(t) \rfloor \le k \}$. Each step increments $\mathrm{diagA}(s, k)$ by $0$ or $1$, producing a grid sequence `gridProject s : GridSeq` with integer position $2 \cdot \mathrm{diagA}(s, k) - k$.
- Evaluating over nonnegative rationals gives a countable-union characterization proving `measurable_gridProject`.
- Whenever two continuous paths meet with $(\delta_1, \delta_2) = (1, 1)$ at time $t_0$, setting $k_0 = \lfloor u_1(t_0) \rfloor + \lfloor v_1(t_0) \rfloor \le t_0$ forces the projected grid paths to meet at or before $k_0$ (`orientedMeetingTime_gridProject_le`). Pushing forward any mixed strategy by `gridProject` proves `directedRendezvousValue_eq_gridInf`.

## 3. Finite-horizon reduction and $\mathbb{Z}_2$ copositive Cholesky duality (`DirectedLower.lean`)

- **Measure-theoretic finite-horizon reduction.** Han et al. (2008, Lemma 4) bounds $R_U$ below by a finite-horizon fractional quadratic program on length-$n$ grid prefixes. Our proof avoids both disintegration and any assumption that an optimal mixed strategy exists: for any probability measure $\mu$ on `GridSeq` and any $c < n$, conditioning directly on the unmet prefix events via elementary restricted-measure normalization yields a distribution $x$ over the $2^n$ length-$n$ prefixes satisfying
  $$\text{dirExpectedTime}(\mu) \ge c \quad \text{whenever} \quad x^\top \bigl(A_{\text{full}} - c(J - P_{\text{unmet}})\bigr) x \ge 0$$
  (or more directly, the exact fractional inequality $x^\top M_n x \ge c \bigl(1 - x^\top P_n x\bigr)$).
- **$\mathbb{Z}_2$ reflection symmetry and copositive Cholesky bridge (`directedRendezvousValue_ge_of_cholesky_blocks`).** Pairing each prefix $g$ with its negation $\bar{g}$ splits the $2^n \times 2^n$ matrix into symmetric and antisymmetric blocks of size $K = 2^{n-1}$ governed by integer matrices $A_4$ and $C_4$. For integers $p, q, B > 0$ with $p/q < n$ and integer lower-triangular factor matrices $L_+, L_- \in \mathbb{Z}^{K \times K}$, verifying the two **entrywise** inequalities
  $$2q(L_+ L_+^\top + L_- L_-^\top) \le_{\text{entrywise}} B^2\bigl(q A_4 - 4p(J - I)\bigr),$$
  $$2q(L_+ L_+^\top - L_- L_-^\top) \le_{\text{entrywise}} B^2\bigl(q C_4 - 4p J\bigr)$$
  exhibits a copositive (PSD plus entrywise nonnegative) decomposition of the quadratic form on the nonnegative orthant, proving $p/q \le R_U \le R^s$.

## 4. Pure-kernel $n = 9$ lower-bound certificate (`KroneckerDot.lean`, `LowerCertData.lean`, `LowerCertPrefix*.lean`, `LowerCert.lean`)

- For $n = 9$ ($K = 256$ prefixes starting with $+1$), $p = 4199$, $q = 1000$, and scale $B = 100000$, we store the lower-triangular integer factors $L_+$ and $L_-$ in compact 20-bit triangular form inside the zero-Mathlib-import module `LowerCertData.lean`.
- Rather than expanding $256 \times 256$ products entry by entry in Lean's kernel, each 256-entry row is unpacked into a single huge base-$2^{49}$ integer (Kronecker substitution, with radix $R = 2^{49} > 256 \cdot (2^{20})^2 = 2^{48}$). A single big-integer multiplication computes the exact biased inner product $\sum_k (L_{ik} + M)(L_{jk} + M)$ in one GMP limb product, extracted by a single division and remainder (`kronecker_dot_eq` in `KroneckerDot.lean`).
- Eleven zero-Mathlib-import dyadic-prefix shards (`LowerCertPrefixMMMM.lean` through `LowerCertPrefixPP.lean`) certify all $32{,}896$ upper-triangular pairs $(i \le j)$ via `decide +kernel`.
- `LowerCert.lean` combines the 11 shards into `lowerCert_hA` and `lowerCert_hC`, and `Main.lean` invokes `directedRendezvousValue_ge_of_cholesky_blocks` to prove `directedRendezvousValue_ge` ($4199/1000 \le R_U$) and `symmetricRendezvousValue_ge` ($4199/1000 \le R^s$).

## 5. General $n$-Markovian renewal upper bound (`MarkovianUpper.lean`)

- Given a finite family of length-$n$ grid generators `gens : Fin m → (Fin n → Bool)` with integer weights `w : Fin m → ℕ` summing to $D > 0$, we define the exact finite-horizon block meeting sums `blockM4` and unmet counts `blockP4` across all four orientations, together with the pairwise **distance-preserving** condition `IsDistancePreserving`: whenever two oriented blocks fail to meet by time $n$, their signed displacements at time $n$ agree, so the players remain at signed distance $2$ at the start of the next $n$-step block.
- Using `Measure.infinitePi`, we construct the i.i.d. re-randomized $n$-Markovian mixed strategy `markovMixed` on `PureStrategy`.
- Truncating the meeting time at block boundaries $k n$ and applying Fubini/Tonelli plus monotone convergence (`lintegral_iSup`) proves `symmetricRendezvousValue_le_markov`:
  $$R^s \le \frac{\sum_{i,j} w_i w_j m_4(i, j)}{4 D^2 - \sum_{i,j} w_i w_j p_4(i, j)}.$$

## 6. Pure-kernel $n = 18$ upper-bound certificate (`UpperCertData.lean`, `UpperCertPrefix*.lean`, `UpperCert.lean`)

- `UpperCertData.lean` (zero Mathlib imports) stores a distance-preserving clique of 372 length-18 generators starting with step $+1$, with integer weights summing to $D = 10000$, total meeting numerator $\mathrm{numM} = 1697999546$, and total unmet numerator $\mathrm{numP} = 894828$.
- For each pair $(i, j)$ in the upper triangle, pure-`Nat` orientation scanners (`meetPP`, `meetMM`, `meetMP`) check distance preservation and accumulate $(m_4, p_4)$ in base-$(10^7, 10^{13})$ packed integers.
- Twelve zero-Mathlib-import dyadic-prefix shards (`UpperCertPrefixMMMM.lean` through `UpperCertPrefixPMMM.lean`) certify all 372 rows under `decide +kernel`.
- `UpperCert.lean` proves decoding soundness for the packed scanners, invokes `symmetricRendezvousValue_le_markov`, and concludes
  $$R^s \le \frac{1697999546}{4 \cdot 10000^2 - 894828} = \frac{1697999546}{399105172} < \frac{425452}{100000}$$
  (`symmetricRendezvousValue_le`).
- `Main.lean` combines both halves into `symmetricRendezvousValue_bounds` and assembles the single Palomar Comparator-checked master theorem `alpern_symmetric_rendezvous_bounds` (`4199 / 1000 ≤ R_U ∧ R_U ≤ R^s ∧ R^s ≤ 425452 / 100000`).
