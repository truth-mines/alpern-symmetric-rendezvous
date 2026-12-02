module

public import AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `MMPM` (`[32, 48)`)

Verifies all 3,464 upper-triangular Cholesky inequalities `(i, j)` with `32 ≤ i < 48`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 4000000

namespace AlpernRendezvous

theorem lowerCert_checkPrefixMMPM : checkRangeGo 32 48 allRows = true := by
  decide +kernel

end AlpernRendezvous
