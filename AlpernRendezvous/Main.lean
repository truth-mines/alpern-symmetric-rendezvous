module

public import AlpernRendezvous.DirectedLower
public import AlpernRendezvous.LowerCert
public import AlpernRendezvous.UpperCert

/-!
# Headline Bounds for Alpern's Symmetric Rendezvous Value on the Line

Assembles the formally proved lower and upper bounds, culminating in the single Palomar
Comparator-checked master theorem `alpern_symmetric_rendezvous_bounds`:

* `directedRendezvousValue_ge`: `4199 / 1000 ≤ R_U` (`4.199 ≤ R_U`) via the `n = 9`
  `Z₂`-symmetric integer Cholesky certificate (`LowerCert`, `DirectedLower`).
* `symmetricRendezvousValue_ge`: `4199 / 1000 ≤ R^s` via `R_U ≤ R^s`.
* `symmetricRendezvousValue_bounds`: `4199 / 1000 ≤ R^s ∧ R^s ≤ 425452 / 100000`,
  combining `symmetricRendezvousValue_ge` with `symmetricRendezvousValue_le` from `UpperCert`.
* `alpern_symmetric_rendezvous_bounds`:
  `4199 / 1000 ≤ R_U ∧ R_U ≤ R^s ∧ R^s ≤ 425452 / 100000`, combining `directedRendezvousValue_ge`,
  `directedRendezvousValue_le_symmetricRendezvousValue`, and `symmetricRendezvousValue_le`.
-/

set_option autoImplicit false

@[expose] public section

namespace AlpernRendezvous

open scoped ENNReal

/-- Lower bound on the directed-line symmetric rendezvous value `R_U`:
`4199 / 1000 = 4.199 ≤ R_U` (improving Han–Du–Vera–Zuluaga 2008's `4.1520` by `0.0470`),
proved via the `n = 9` (`K = 256`, `B = 100000`) `Z₂`-symmetric integer Cholesky certificate
without assuming existence of an optimal mixed strategy. -/
theorem directedRendezvousValue_ge :
    ENNReal.ofReal (4199 / 1000) ≤ directedRendezvousValue := by
  have h := directedRendezvousValue_ge_of_cholesky_blocks 9 (by decide) 4199 1000 100000
    (by decide) (by decide) (by exact_mod_cast (by decide : 4199 < 9 * 1000))
    lowerCertLp lowerCertLm lowerCert_hA lowerCert_hC
  simpa using h

/-- Lower bound on Alpern's symmetric rendezvous value on the line:
`4199 / 1000 = 4.199 ≤ R^s` (improving Han–Du–Vera–Zuluaga 2008's `4.1520` by `0.0470`). -/
theorem symmetricRendezvousValue_ge :
    ENNReal.ofReal (4199 / 1000) ≤ symmetricRendezvousValue :=
  le_trans directedRendezvousValue_ge directedRendezvousValue_le_symmetricRendezvousValue

/-- Combined enclosure `4.199 ≤ R^s ≤ 4.25452` for Alpern's symmetric rendezvous value on
the line, cutting `47.3%` of the open interval `(4.1520, 4.2574)` of
Han–Du–Vera–Zuluaga (2008). -/
theorem symmetricRendezvousValue_bounds :
    ENNReal.ofReal (4199 / 1000) ≤ symmetricRendezvousValue ∧
      symmetricRendezvousValue ≤ ENNReal.ofReal (425452 / 100000) :=
  ⟨symmetricRendezvousValue_ge, symmetricRendezvousValue_le⟩

/-- **Alpern's symmetric rendezvous value on the line**:
`4199 / 1000 ≤ R_U ≤ R^s ≤ 425452 / 100000` (`4.199 ≤ R_U ≤ R^s ≤ 4.25452`), simultaneously
tightening both endpoints of Han–Du–Vera–Zuluaga (2008)'s `(4.1520, 4.2574)` interval. -/
theorem alpern_symmetric_rendezvous_bounds :
    ENNReal.ofReal (4199 / 1000) ≤ directedRendezvousValue ∧
      directedRendezvousValue ≤ symmetricRendezvousValue ∧
      symmetricRendezvousValue ≤ ENNReal.ofReal (425452 / 100000) :=
  ⟨directedRendezvousValue_ge, directedRendezvousValue_le_symmetricRendezvousValue,
    symmetricRendezvousValue_le⟩

end AlpernRendezvous
