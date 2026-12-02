module

public import AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `MMMM` (`[0, 16)`)

Verifies all 3,976 upper-triangular Cholesky inequalities `(i, j)` with `0 ≤ i < 16`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 4000000

namespace AlpernRendezvous

theorem lowerCert_checkPrefixMMMM : checkRangeGo 0 16 allRows = true := by
  decide +kernel

end AlpernRendezvous
