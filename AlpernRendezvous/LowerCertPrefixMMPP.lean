module

public import AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked `n = 9` Directed-Line Lower-Bound Shard: Prefix `MMPP` (`[48, 64)`)

Verifies all 3,208 upper-triangular Cholesky inequalities `(i, j)` with `48 ≤ i < 64`
and `i ≤ j < 256` via pure-kernel Kronecker arithmetic (`decide +kernel`).
-/

set_option autoImplicit false

@[expose] public section
set_option maxHeartbeats 4000000

namespace AlpernRendezvous

theorem lowerCert_checkPrefixMMPP : checkRangeGo 48 64 allRows = true := by
  decide +kernel

end AlpernRendezvous
