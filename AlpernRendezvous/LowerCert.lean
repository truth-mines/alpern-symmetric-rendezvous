module

public import AlpernRendezvous.Defs
public import AlpernRendezvous.KroneckerDot
public import AlpernRendezvous.LowerCertData
public import AlpernRendezvous.LowerCertPrefixMMMM
public import AlpernRendezvous.LowerCertPrefixMMMP
public import AlpernRendezvous.LowerCertPrefixMMPM
public import AlpernRendezvous.LowerCertPrefixMMPP
public import AlpernRendezvous.LowerCertPrefixMPMM
public import AlpernRendezvous.LowerCertPrefixMPMP
public import AlpernRendezvous.LowerCertPrefixMPPM
public import AlpernRendezvous.LowerCertPrefixMPPP
public import AlpernRendezvous.LowerCertPrefixPMM
public import AlpernRendezvous.LowerCertPrefixPMP
public import AlpernRendezvous.LowerCertPrefixPP

/-!
# Assembled `n = 9` Directed-Line Lower-Bound Cholesky Certificate (`f = 4199 / 1000`)

Combines all 11 kernel-verified dyadic-prefix shards (`LowerCertPrefixMMMM` through
`LowerCertPrefixPP`, covering all 32,896 upper-triangular pairs `(i, j)` with `0 ≤ i ≤ j < 256`)
with `KroneckerDot.checkPair_sound` to discharge the exact `A` and `C` block matrix inequalities
for `n = 9`, `p = 4199`, `q = 1000`, `B = 100000`.
-/

set_option autoImplicit false

@[expose] public section

namespace AlpernRendezvous

private lemma lowerCert_checkPair_le {i j : Fin (2 ^ (9 - 1))} (hij : i.1 ≤ j.1) :
    checkPair
      (mkRow i.1 (lowerCertCompactData.getD i.1 (0, 0)).1 (lowerCertCompactData.getD i.1 (0, 0)).2)
      (mkRow j.1 (lowerCertCompactData.getD j.1 (0, 0)).1 (lowerCertCompactData.getD j.1 (0, 0)).2) =
      true := by
  have hj : j.1 < lowerCertCompactData.length := by
    rw [lowerCertCompactData_length]
    exact j.2
  by_cases h16 : i.1 < 16
  · exact checkRangeGo_indexedRows_sound lowerCertCompactData 0 16 lowerCert_checkPrefixMMMM
      (by omega) h16 hij hj
  · by_cases h32 : i.1 < 32
    · exact checkRangeGo_indexedRows_sound lowerCertCompactData 16 32 lowerCert_checkPrefixMMMP
        (by omega) h32 hij hj
    · by_cases h48 : i.1 < 48
      · exact checkRangeGo_indexedRows_sound lowerCertCompactData 32 48 lowerCert_checkPrefixMMPM
          (by omega) h48 hij hj
      · by_cases h64 : i.1 < 64
        · exact checkRangeGo_indexedRows_sound lowerCertCompactData 48 64 lowerCert_checkPrefixMMPP
            (by omega) h64 hij hj
        · by_cases h80 : i.1 < 80
          · exact checkRangeGo_indexedRows_sound lowerCertCompactData 64 80 lowerCert_checkPrefixMPMM
              (by omega) h80 hij hj
          · by_cases h96 : i.1 < 96
            · exact checkRangeGo_indexedRows_sound lowerCertCompactData 80 96 lowerCert_checkPrefixMPMP
                (by omega) h96 hij hj
            · by_cases h112 : i.1 < 112
              · exact checkRangeGo_indexedRows_sound lowerCertCompactData 96 112 lowerCert_checkPrefixMPPM
                  (by omega) h112 hij hj
              · by_cases h128 : i.1 < 128
                · exact checkRangeGo_indexedRows_sound lowerCertCompactData 112 128 lowerCert_checkPrefixMPPP
                    (by omega) h128 hij hj
                · by_cases h160 : i.1 < 160
                  · exact checkRangeGo_indexedRows_sound lowerCertCompactData 128 160 lowerCert_checkPrefixPMM
                      (by omega) h160 hij hj
                  · by_cases h192 : i.1 < 192
                    · exact checkRangeGo_indexedRows_sound lowerCertCompactData 160 192 lowerCert_checkPrefixPMP
                        (by omega) h192 hij hj
                    · exact checkRangeGo_indexedRows_sound lowerCertCompactData 192 256 lowerCert_checkPrefixPP
                        (by omega) i.2 hij hj

/-- Exact integer Cholesky inequality for the `A`-block (same starting direction) at `n = 9`,
certifying `f = 4199 / 1000 = 4.199` with scaling factor `B = 100000`. -/
theorem lowerCert_hA : ∀ i j : Fin (2 ^ (9 - 1)),
    2 * (1000 : ℤ) * (∑ k : Fin (2 ^ (9 - 1)), lowerCertLp i k * lowerCertLp j k +
                      ∑ k : Fin (2 ^ (9 - 1)), lowerCertLm i k * lowerCertLm j k) ≤
    (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (dirA4 9 i j : ℤ) - if i = j then 0 else 4 * (4199 : ℤ)) := by
  intro i j
  rcases le_total i.1 j.1 with hij | hji
  · exact (checkPair_sound i j _ _ _ _ (lowerCert_checkPair_le hij)).1
  · exact (checkPair_sound j i _ _ _ _ (lowerCert_checkPair_le hji)).2.1

/-- Exact integer Cholesky inequality for the `C`-block (opposite starting directions) at `n = 9`,
certifying `f = 4199 / 1000 = 4.199` with scaling factor `B = 100000`. -/
theorem lowerCert_hC : ∀ i j : Fin (2 ^ (9 - 1)),
    2 * (1000 : ℤ) * (∑ k : Fin (2 ^ (9 - 1)), lowerCertLp i k * lowerCertLp j k -
                      ∑ k : Fin (2 ^ (9 - 1)), lowerCertLm i k * lowerCertLm j k) ≤
    (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (dirC4 9 i j : ℤ) - 4 * (4199 : ℤ)) := by
  intro i j
  rcases le_total i.1 j.1 with hij | hji
  · exact (checkPair_sound i j _ _ _ _ (lowerCert_checkPair_le hij)).2.2.1
  · exact (checkPair_sound j i _ _ _ _ (lowerCert_checkPair_le hji)).2.2.2

end AlpernRendezvous
