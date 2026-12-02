module

public import AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `MPPM` (`[96, 112)`)

Verifies all 2,440 upper-triangular Cholesky inequalities `(i, j)` with `96 ≤ i < 112`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 4000000

namespace AlpernRendezvous

theorem lowerCert_checkPrefixMPPM : checkRangeGo 96 112 allRows = true := by
  decide +kernel

end AlpernRendezvous
