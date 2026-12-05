# Alpern's symmetric rendezvous value on the line (Lean 4)

Machine-checked Lean 4.35.0 formalization proving

$$\frac{4199}{1000} \le R_U \le R^s \le \frac{425452}{100000}$$

($4.199 \le R_U \le R^s \le 4.25452$) for Alpern's symmetric rendezvous value $R^s$ and the directed-line symmetric rendezvous value $R_U$ on the real line with initial distance $2$.

## Main results

Two identical players start at distance $2$ on $\mathbb{R}$ with independent uniform initial orientations $\delta_1, \delta_2 \in \{-1, +1\}$, move at maximum speed $1$ along continuous paths (`PureStrategy`, equipped with the pointwise convergence topology and its Borel $\sigma$-algebra), and must follow the same Borel probability measure (`MixedStrategy`). The **symmetric rendezvous value** on the undirected line is

$$R^s = \inf_{x} \mathbb{E}_{s_1, s_2 \sim x}\!\left[\frac{1}{4}\sum_{\delta_1, \delta_2 \in \{\pm 1\}} \inf\{t \ge 0 : \delta_1 s_1(t) = 2 + \delta_2 s_2(t)\}\right],$$

and the **directed-line rendezvous value** $R_U$ is the corresponding infimum when both players share a common orientation ($\delta_1 = \delta_2$, satisfying $R_U \le R^s$).

This formalization simultaneously tightens both endpoints of the published benchmark interval $(4.1520, 4.2574)$ of Q. Han, D. Du, J. C. Vera, and L. F. Zuluaga (*Operations Research* 56(3), 2008, pp. 772–782, [doi:10.1287/opre.1070.0439](https://doi.org/10.1287/opre.1070.0439)), cutting **47.3%** of that gap (and also exceeding the $4.1820$ lower bound mentioned without published derivation in Richard Weber's research notes by $+0.0170$):

| Quantity | Prior published benchmark (Han–Du–Vera–Zuluaga 2008) | Proved bound | Improvement |
| :--- | :--- | :--- | :--- |
| Lower bound on $R_U$ and $R^s$ | $4.1520$ ($n = 7$, SDP) | $\frac{4199}{1000} = 4.199$ ($n = 9$, exact integer Cholesky) | $+0.0470$ |
| Upper bound on $R^s$ | $4.2574$ ($n = 15$, 128 generators) | $\frac{425452}{100000} = 4.25452$ ($n = 18$, 372 generators, exact $\frac{1697999546}{399105172} \approx 4.25451652$) | $-0.00288$ |
| Open interval width | $0.1054$ | $0.05552$ | $-47.3\%$ |

### Compared master theorem

[`Challenge.lean`](Challenge.lean) declares the project's minimal continuous-time definitions using Mathlib (`PureStrategy`, `MixedStrategy`, `orientedMeetingTime`, `symmMeetingTime`, `dirMeetingTime`, `symmetricRendezvousValue`, `directedRendezvousValue`) and a single Palomar Comparator-checked master theorem **`AlpernRendezvous.alpern_symmetric_rendezvous_bounds`** ([`AlpernRendezvous/Main.lean`](AlpernRendezvous/Main.lean)), verified with zero `sorry` outside `Challenge.lean`, zero `native_decide`, zero warnings in solution modules, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```lean
theorem AlpernRendezvous.alpern_symmetric_rendezvous_bounds :
    ENNReal.ofReal (4199 / 1000) ≤ directedRendezvousValue ∧
      directedRendezvousValue ≤ symmetricRendezvousValue ∧
      symmetricRendezvousValue ≤ ENNReal.ofReal (425452 / 100000)
```

All five individual component and enclosure theorems also remain proved and exported in the solution modules:

| Theorem | Module | Statement |
| :--- | :--- | :--- |
| `AlpernRendezvous.directedRendezvousValue_le_symmetricRendezvousValue` | `AlpernRendezvous/Defs.lean` | `directedRendezvousValue ≤ symmetricRendezvousValue` |
| `AlpernRendezvous.directedRendezvousValue_ge` | `AlpernRendezvous/Main.lean` | `ENNReal.ofReal (4199 / 1000) ≤ directedRendezvousValue` |
| `AlpernRendezvous.symmetricRendezvousValue_ge` | `AlpernRendezvous/Main.lean` | `ENNReal.ofReal (4199 / 1000) ≤ symmetricRendezvousValue` |
| `AlpernRendezvous.symmetricRendezvousValue_le` | `AlpernRendezvous/UpperCert.lean` | `symmetricRendezvousValue ≤ ENNReal.ofReal (425452 / 100000)` |
| `AlpernRendezvous.symmetricRendezvousValue_bounds` | `AlpernRendezvous/Main.lean` | `ENNReal.ofReal (4199 / 1000) ≤ symmetricRendezvousValue ∧ symmetricRendezvousValue ≤ ENNReal.ofReal (425452 / 100000)` |

## Background

- **Alpern (1995)** ([doi:10.1137/S0363012993249195](https://doi.org/10.1137/S0363012993249195)) introduced the symmetric rendezvous search problem on the line and proved $R^s \le 5$.
- **Anderson and Essegaier (1995)** ([doi:10.1137/S0363012993260707](https://doi.org/10.1137/S0363012993260707)) improved the upper bound to $4.5678$.
- **Baston and Gal (1998)** ([doi:10.1137/S0363012996314130](https://doi.org/10.1137/S0363012996314130)) analyzed rendezvous on the line with unknown initial distance distributions, and **Baston (1999)** (*Naval Research Logistics* 46(3), pp. 335–340) lowered the symmetric bound to $4.4182$.
- **Alpern and Gal (2003)** ([doi:10.1007/b100809](https://doi.org/10.1007/b100809)) and **Alpern (2013)** ([doi:10.1007/978-1-4614-6825-7_14](https://doi.org/10.1007/978-1-4614-6825-7_14)) surveyed rendezvous search games and highlighted determining $R^s$ as a central open problem.
- **Uthaisombut (2006)** gave a working-paper upper bound of $4.3931$.
- **Han, Du, Vera, and Zuluaga (2008)** ([doi:10.1287/opre.1070.0439](https://doi.org/10.1287/opre.1070.0439)) proved the grid domination theorem, reduced the directed-line lower bound to a finite-horizon fractional quadratic program, introduced distance-preserving Markovian strategies, established $4.1520 < R_U \le R^s < 4.2574$, and conjectured $R^s = 4.25$.

## Proof overview

See [`PROOF.md`](PROOF.md) for the mathematical and Lean module walkthrough.

1. **Continuous-time definitions (`ChallengeDefs.lean`, `Defs.lean`)**: defines `PureStrategy` (1-Lipschitz paths with `s 0 = 0`), the pointwise/compact-open Borel space, `MixedStrategy`, `orientedMeetingTime`, `symmMeetingTime`, `dirMeetingTime`, `symmetricRendezvousValue` ($R^s$), and `directedRendezvousValue` ($R_U$). Proves $R_U \le R^s$ via random direction reversal and establishes integer-time meeting for grid paths (`GridSeq`, `gridToPure`).
2. **Lower bound ($4.199 \le R_U \le R^s$)**:
   - `GridDomination.lean` proves directed-line grid domination via diagonal coordinates $u(t) = (t + s(t))/2$, $v(t) = (t - s(t))/2$ and a Borel-measurable projection `gridProject : PureStrategy → GridSeq`.
   - `DirectedLower.lean` proves Han et al.'s finite-horizon reduction for every probability measure on `GridSeq` using elementary restricted-measure normalization (without assuming existence of an optimal mixed strategy) and bridges to exact $\mathbb{Z}_2$-symmetric integer Cholesky copositive duality.
   - `KroneckerDot.lean`, `LowerCertData.lean`, `LowerCertPrefix*.lean` (11 shards), and `LowerCert.lean` certify the $n = 9$ ($K = 256$, $B = 100000$) exact integer Cholesky factors $(L_+, L_-)$ across all $32{,}896$ upper-triangular pairs via pure-kernel `decide +kernel`.
3. **Upper bound ($R^s \le 4.25452$)**:
   - `MarkovianUpper.lean` constructs the i.i.d. re-randomized $n$-Markovian mixed strategy over `Measure.infinitePi` for any finite weighted distance-preserving generator family and proves the renewal bound via truncated meeting times and monotone convergence.
   - `UpperCertData.lean`, `UpperCertPrefix*.lean` (12 shards), and `UpperCert.lean` certify a 372-generator length-18 distance-preserving clique ($D = 10000$, $\mathrm{numM} = 1697999546$, $\mathrm{numP} = 894828$) via base-$(10^7, 10^{13})$ packed pure-`Nat` scanners under `decide +kernel`, giving $R^s \le \frac{1697999546}{399105172} < \frac{425452}{100000}$.

## Repository layout

- `Challenge.lean` — Standalone challenge file declaring the core definitions and the single compared master theorem `AlpernRendezvous.alpern_symmetric_rendezvous_bounds` (`sorry` stub) for Palomar Comparator verification.
- `Solution.lean` — Solution entrypoint exporting `AlpernRendezvous`.
- `AlpernRendezvous.lean` — Package root importing `AlpernRendezvous.Main`.
- `AlpernRendezvous/ChallengeDefs.lean` — Minimal definitions kept byte-identical with `Challenge.lean`.
- `AlpernRendezvous/Defs.lean` — Topology, second-countability, Borel measurability, $R_U \le R^s$, and grid strategies.
- `AlpernRendezvous/GridDomination.lean` — Directed-line grid domination (`directedRendezvousValue_eq_gridInf`).
- `AlpernRendezvous/DirectedLower.lean` — Finite-horizon reduction and $\mathbb{Z}_2$ copositive Cholesky duality.
- `AlpernRendezvous/KroneckerDot.lean`, `LowerCertData.lean`, `LowerCertPrefix*.lean` (11 files), `LowerCert.lean` — Pure-kernel $n = 9$ lower-bound certificate.
- `AlpernRendezvous/MarkovianUpper.lean` — Infinite-product $n$-Markovian renewal upper bound.
- `AlpernRendezvous/UpperCertData.lean`, `UpperCertPrefix*.lean` (12 files), `UpperCert.lean` — Pure-kernel $n = 18$ 372-generator upper-bound certificate.
- `AlpernRendezvous/Main.lean` — Proves `directedRendezvousValue_ge`, `symmetricRendezvousValue_ge`, `symmetricRendezvousValue_bounds`, and the compared master theorem `alpern_symmetric_rendezvous_bounds`.
- `comparator.json`, `formalization.yaml`, `.zenodo.json`, `.github/workflows/palomar-preflight.yml` — Palomar Comparator and Zenodo metadata.

## Verification

With Lean `v4.35.0` (managed by `elan`):

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

All builds and checks complete with zero warnings in solution modules, zero `sorry` outside `Challenge.lean`, zero `native_decide`, and only `{propext, Classical.choice, Quot.sound}`.

## License

MIT License. See [`LICENSE`](LICENSE).
