module

public import AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `MPMP` (`[80, 96)`)

Verifies all 2,696 upper-triangular Cholesky inequalities `(i, j)` with `80 ≤ i < 96`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 4000000

namespace AlpernRendezvous

theorem lowerCert_checkPrefixMPMP : checkRangeGo 80 96 allRows = true := by
  decide +kernel

end AlpernRendezvous
