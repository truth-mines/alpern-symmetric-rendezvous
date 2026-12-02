module

public import AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `PP` (`[192, 256)`)

Verifies all 2,080 upper-triangular Cholesky inequalities `(i, j)` with `192 ≤ i < 256`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 4000000

namespace AlpernRendezvous

theorem lowerCert_checkPrefixPP : checkRangeGo 192 256 allRows = true := by
  decide +kernel

end AlpernRendezvous
