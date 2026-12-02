module

public import AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `MMMP` (`[16, 32)`)

Verifies all 3,720 upper-triangular Cholesky inequalities `(i, j)` with `16 ≤ i < 32`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 4000000

namespace AlpernRendezvous

theorem lowerCert_checkPrefixMMMP : checkRangeGo 16 32 allRows = true := by
  decide +kernel

end AlpernRendezvous
