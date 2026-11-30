import FormalConjectures.ErdosProblems.«436»

/-! The bound comes from small squares and is attained on a prime progression. -/

open Erdos436 Filter

lemma OMA.nz {p a : ℕ} (ha : 0 < a) (hp : a < p) : (a : ZMod p) ≠ 0 := fun h =>
  hp.not_ge (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).1 h))

lemma OMA.qs {p a : ℕ} (h : IsPowerResidue 2 p a) : IsSquare (a : ZMod p) :=
  let ⟨_, x, h⟩ := h; ⟨x, by rw [← h, sq]⟩

lemma OMA.rs {p a : ℕ} (hz : (a : ZMod p) ≠ 0) (h : IsSquare (a : ZMod p)) : IsPowerResidue 2 p a :=
  let ⟨x, h⟩ := h; ⟨hz, x, by rw [h, sq]⟩

lemma OMA.sm {p a b : ℕ} (hsq : b ^ 2 = a := by decide) (ha : 0 < a := by decide)
    (hp : a < p := by omega) : IsPowerResidue 2 p a :=
  OMA.rs (OMA.nz ha hp) ⟨b, by rw [← hsq]; push_cast; ring⟩

lemma OMA.pb {p : ℕ} (n : ℕ) (h₀ : IsPowerResidue 2 p n) (h₁ : IsPowerResidue 2 p (n + 1))
    (hn : 1 ≤ n := by decide) : r 2 2 p ≤ n :=
  iInf₂_le n ⟨hn, fun i hi => by interval_cases i; exacts [h₀, h₁]⟩

lemma OMA.up (p : ℕ) (hp : p.Prime) (h : 10 < p) : r 2 2 p ≤ 9 := by
  have := Fact.mk hp
  by_cases h2 : IsPowerResidue 2 p 2
  · exact (OMA.pb 1 (OMA.sm (b := 1)) h2).trans (by decide)
  by_cases h3 : IsPowerResidue 2 p 3
  · exact (OMA.pb 3 h3 (OMA.sm (b := 2))).trans (by decide)
  by_cases h5 : IsPowerResidue 2 p 5
  · exact (OMA.pb 4 (OMA.sm (b := 2)) h5).trans (by decide)
  have z := OMA.nz (p := p) (a := 10) (by decide) (by omega)
  refine OMA.pb 9 (OMA.sm (b := 3)) (OMA.rs z ((quadraticChar_one_iff_isSquare z).1 ?_))
  rw [show (10 : ℕ) = 2 * 5 from rfl, Nat.cast_mul, map_mul,
    quadraticChar_neg_one_iff_not_isSquare.2 (mt (OMA.rs (OMA.nz (by decide) (by omega))) h2),
    quadraticChar_neg_one_iff_not_isSquare.2 (mt (OMA.rs (OMA.nz (by decide) (by omega))) h5)]
  rfl

lemma OMA.low (p : ℕ) (hp : p.Prime) (h10 : 10 < p) (hpmod : p ≡ 437 [MOD 3360]) : 9 ≤ r 2 2 p := by
  have := Fact.mk hp
  have k (m) (h0 : 0 < m) (h8 : m ≤ 8) (h : IsPowerResidue 2 p m) : jacobiSym m 437 ≠ -1 := by
    rw [jacobiSym.mod_right' _ (by decide), ← (hpmod.of_dvd (by interval_cases m <;> norm_num) : p % (4 * m) = _),
      ← jacobiSym.mod_right' _ (hp.odd_of_ne_two (by omega)), Ne, ZMod.nonsquare_iff_jacobiSym_eq_neg_one, not_not]
    simpa using OMA.qs h
  refine le_iInf₂ fun n ⟨hn, h⟩ => ?_
  suffices 9 ≤ n by exact_mod_cast this
  by_contra! hlt
  have a := k n hn (by omega) (h 0 (by decide))
  have b := fun h9 => k (n + 1) (by omega) h9 (h 1 (by decide))
  revert a b
  interval_cases n <;> norm_num

theorem OMA.solution : type_of% @Erdos436.erdos_436.variants.two_two := by
  rw [Erdos436.runLimsup, Filter.limsup_eq]
  apply le_antisymm
  · apply sInf_le
    change ∀ᶠ p in (atTop ⊓ 𝓟 {p : ℕ | p.Prime}), r 2 2 p ≤ 9
    apply eventually_inf_principal.mpr
    filter_upwards [eventually_ge_atTop (11 : ℕ)] with p hp hprime
    exact OMA.up p hprime (by omega)
  · apply le_sInf
    intro b hb
    obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_inf_principal.mp (show ∀ᶠ p in (atTop ⊓ 𝓟 {p : ℕ | p.Prime}), r 2 2 p ≤ b from hb))
    obtain ⟨p, hp, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 10)
      (q := 3360) (a := 437) (by decide) (by decide)
    exact (OMA.low p hprime ((le_max_right B 10).trans_lt hp) hmod).trans
      (hB p ((le_max_left B 10).trans hp.le) hprime)
