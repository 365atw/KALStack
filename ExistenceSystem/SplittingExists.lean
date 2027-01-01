module

public import ExistenceSystem.KAL16

/-!
# KAL16. Prime splitting in ℤ[φ]

`splittingData` constructs the prime ideals used in §2.4 of the Note.
For 2, 3, 7 and 127, a factor of norm p would give a root of X² − X − 1
modulo p. For 5, 11 and 31 we exhibit generators and compute their products
with their conjugates.

The three results below specialize KAL16 to these ideals. Exhaustiveness
through norm 10¹⁰ remains a separate assumption (`ExhaustiveToBound`).

All mathematics: Kari A Light.
-/

@[expose] public section

noncomputable section

namespace ExistenceSystem.KAL16.Concrete

open NumberField Ideal

local notation "R" => 𝓞 K

def t : R := ⟨phi, by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X - (1 : Polynomial ℤ), ?_, ?_⟩
  · monicity!
  · simp [phi_sq]⟩

lemma tsq : t ^ 2 = t + 1 := by
  apply RingOfIntegers.ext
  change phi ^ 2 = phi + 1
  exact phi_sq

lemma st : sigma t = 1 - t := by
  apply RingOfIntegers.ext
  change conjHom phi = 1 - phi
  exact conjHom_phi

lemma normCast (p : ℕ) : absNorm (span {(p : R)}) = p ^ 2 := by
  rw [absNorm_span_natCast, RingOfIntegers.rank, finrank_K]

lemma inert (p : ℕ) (hp : p.Prime) (no : ∀ x : ZMod p, x ^ 2 ≠ x + 1) :
    Prime (span {(p : R)}) := by
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  constructor
  · rw [Ideal.isUnit_iff, ← absNorm_eq_one_iff, normCast]
    have := hp.two_le
    nlinarith
  intro I J e
  have h := congrArg (Ideal.absNorm (S := R)) e
  rw [normCast, map_mul] at h
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp (show absNorm I ∣ p ^ 2 from ⟨_, h⟩)
  interval_cases k
  · left
    rw [Ideal.isUnit_iff, ← absNorm_eq_one_iff, he, pow_zero]
  · rw [pow_one] at he
    have hc : Nat.card (R ⧸ I) = p := he
    let := Nat.finite_of_card_ne_zero (hc ▸ hp.ne_zero : Nat.card (R ⧸ I) ≠ 0)
    let := Fintype.ofFinite (R ⧸ I)
    let f :=
      (ZMod.ringEquivOfPrime (R ⧸ I) hp (by rwa [← Nat.card_eq_fintype_card])).symm.toRingHom.comp
        (Ideal.Quotient.mk I)
    exact (no (f t) (by simpa only [map_pow, map_add, map_one] using congrArg f tsq)).elim
  · right
    rw [Ideal.isUnit_iff, ← absNorm_eq_one_iff]
    rw [he] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
      (by simpa using h.symm : p ^ 2 * absNorm J = p ^ 2 * 1)

lemma conjSpan (x : R) : conjIdeal (span {x}) = span {sigma x} := by
  rw [conjIdeal, Ideal.map_span, Set.image_singleton]; rfl

lemma splitNorm (x : R) (p : ℕ) (h : span {(p : R)} = span {x} * conjIdeal (span {x})) :
    absNorm (span {x}) = p := by
  have he : absNorm (span {x}) = absNorm (conjIdeal (span {x})) :=
    Nat.card_congr (Ideal.quotientEquiv _ _ sigma rfl).toEquiv
  have hh := normCast p
  rw [h, map_mul, ← he] at hh
  nlinarith

lemma normPrime {I : Ideal R} {p : ℕ} (he : absNorm I = p) (hp : p.Prime) : Prime I :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (Ideal.irreducible_of_irreducible_absNorm (by
      rw [he, Nat.irreducible_iff_prime]; exact Nat.prime_iff.mp hp))

lemma different (x : R) (p n : ℕ) (hn : absNorm (span {x}) = p)
    (tr : x + sigma x = n) (nd : ¬ p ∣ n ^ 2) : span {x} ≠ span {sigma x} := by
  intro e
  apply nd
  rw [← hn, ← normCast]
  apply absNorm_dvd_absNorm_of_le
  rw [span_singleton_le_iff_mem, ← tr]
  exact add_mem (Ideal.subset_span (by simp)) (by rw [e]; exact Ideal.subset_span (by simp))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- The ramified prime has generator 2φ − 1. Above 11 and 31 choose 3 + φ and 5 + 2φ. -/
def splittingData : SplittingData := by
  let a := 2 * t - 1
  let b := 3 + t
  let c := 5 + 2 * t
  have ha : span {(5 : R)} = span {a} ^ 2 := by
    rw [span_singleton_pow]
    congr 2
    unfold a
    linear_combination -4 * tsq
  have sa : conjIdeal (span {a}) = span {a} := by
    have e : sigma a = -a := by simp [a, st, map_ofNat]; ring
    rw [conjSpan, e, Ideal.span_singleton_neg]
  have na : absNorm (span {a}) = 5 := by
    apply splitNorm
    rw [sa, ← pow_two]
    norm_num
    exact ha
  have hb : span {(11 : R)} = span {b} * conjIdeal (span {b}) := by
    rw [conjSpan, span_singleton_mul_span_singleton]
    congr 2
    simp only [b, map_add, map_ofNat, st]
    linear_combination tsq
  have nb : absNorm (span {b}) = 11 := splitNorm b 11 (by norm_num; exact hb)
  have hc : span {(31 : R)} = span {c} * conjIdeal (span {c}) := by
    rw [conjSpan, span_singleton_mul_span_singleton]
    congr 2
    simp only [c, map_add, map_mul, map_ofNat, st]
    linear_combination 4 * tsq
  have nc : absNorm (span {c}) = 31 := splitNorm c 31 (by norm_num; exact hc)
  have nb' : absNorm (conjIdeal (span {b})) = 11 :=
    (Nat.card_congr (Ideal.quotientEquiv (span {b}) _ sigma rfl).toEquiv).symm.trans nb
  have nc' : absNorm (conjIdeal (span {c})) = 31 :=
    (Nat.card_congr (Ideal.quotientEquiv (span {c}) _ sigma rfl).toEquiv).symm.trans nc
  refine ⟨span {a}, span {b}, conjIdeal (span {b}), span {c}, conjIdeal (span {c}),
    ?_, ?_, ?_, ?_, normPrime na (by decide), na, ha,
    normPrime nb (by decide), normPrime nb' (by decide), nb, nb', hb, ?_,
    normPrime nc (by decide), normPrime nc' (by decide), nc, nc', hc, ?_, rfl, rfl, sa⟩
  · simpa using inert 2 (by decide) (by decide +kernel)
  · simpa using inert 3 (by decide) (by decide +kernel)
  · simpa using inert 7 (by decide) (by decide +kernel)
  · simpa using inert 127 (by decide) (by decide +kernel)
  · rw [conjSpan]
    exact different b 11 7 nb (by simp [b, st, map_ofNat]; ring) (by decide)
  · rw [conjSpan]
    exact different c 31 12 nc (by simp [c, st, map_ofNat]; ring) (by decide)

theorem four_perfect_ideals :
    (IsPerfect (a₁ splittingData) ∧ IsPerfect (a₂ splittingData) ∧
     IsPerfect (a₃ splittingData) ∧ IsPerfect (a₄ splittingData)) ∧
    (absNorm (a₁ splittingData) = 3928320 ∧ absNorm (a₂ splittingData) = 3928320 ∧
     absNorm (a₃ splittingData) = 3928320 ∧ absNorm (a₄ splittingData) = 3928320) :=
  KAL16.four_perfect_ideals splittingData

theorem sigma_orbits :
    (conjIdeal (a₁ splittingData) = a₂ splittingData ∧
      conjIdeal (a₂ splittingData) = a₁ splittingData ∧
      a₁ splittingData ≠ a₂ splittingData) ∧
    (conjIdeal (a₃ splittingData) = a₄ splittingData ∧
      conjIdeal (a₄ splittingData) = a₃ splittingData ∧
      a₃ splittingData ≠ a₄ splittingData) ∧
    (a₁ splittingData ≠ a₃ splittingData ∧
      a₁ splittingData ≠ a₄ splittingData ∧
      a₂ splittingData ≠ a₃ splittingData ∧
      a₂ splittingData ≠ a₄ splittingData) ∧
    (conjIdeal (a₁ splittingData) ≠ a₁ splittingData ∧
      conjIdeal (a₂ splittingData) ≠ a₂ splittingData ∧
      conjIdeal (a₃ splittingData) ≠ a₃ splittingData ∧
      conjIdeal (a₄ splittingData) ≠ a₄ splittingData) :=
  KAL16.sigma_orbits splittingData

theorem classical_non_lift :
    ¬ IsPerfect (span {(6 : R)}) ∧ ¬ IsPerfect (span {(28 : R)}) ∧
    ¬ IsPerfect (span {(496 : R)}) ∧ ¬ IsPerfect (span {(8128 : R)}) :=
  KAL16.classical_perfect_numbers_do_not_lift splittingData

end ExistenceSystem.KAL16.Concrete

end

end
