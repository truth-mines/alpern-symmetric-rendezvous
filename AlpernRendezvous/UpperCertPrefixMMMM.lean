module

public import AlpernRendezvous.UpperCertData

/-!
# Upper-Bound DP Certificate Shard: Prefix `MMMM`

Kernel-checked upper-triangular row-sum and distance-preserving verification for the 8
generators with step prefix `MMMM` (rows `[0, 8)`, 2948 pairs).
-/

set_option autoImplicit false

@[expose] public section

namespace AlpernRendezvous

theorem upperCert_prefix_MMMM : checkRowsRange 0 8 = true := by
  decide +kernel

end AlpernRendezvous
