module

public import ExistenceSystem.KAL21

/-!
# KAL11. The Ascent

In Kari A Light’s Note, The Ascent is a structural method. It leads from the pentagon
to the icosahedron and dodecahedron, then to the six-dimensional lattice.
The theorem `ascent` proves the key sentence at L466 for the lattice and its pattern.
It does not prove the whole path.

“What is open and never-repeating on this rung is whole and periodic one rung up.”

The upper rung is the lattice `L = A(ℤ⁶)` in ℝ⁶. The lower rung is the pattern cut from it:
the parallel shadows of the lattice points whose perpendicular shadow lies in a bounded window `W`.

* `lattice_periodic` : every lattice vector is a period of the lattice.
* `pattern_never_repeats` : a nonempty pattern with a bounded window has no nonzero period.
* `unique_lift` : every point of the pattern is the shadow of exactly one lattice point.
* `ascent` puts the three together.

The proof uses the injectivity of the two projections on the lattice (KAL20, KAL21).

All mathematics: Kari A Light.
-/

@[expose] public section

noncomputable section

namespace ExistenceSystem.KAL11

open ExistenceSystem.KAL20 ExistenceSystem.KAL21

/-- The pattern on the lower rung: parallel shadows of lattice points whose perpendicular shadow
lies in the window `W`. -/
def pattern (W : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  {x | ∃ v ∈ Icosahedral.lattice, perpProj v ∈ W ∧ parProj v = x}

/-- `t` is a period of `S`: moving `S` by `t` gives `S` back. -/
def IsPeriod {n : ℕ} (S : Set (Fin n → ℝ)) (t : Fin n → ℝ) : Prop :=
  ∀ x, x ∈ S ↔ x + t ∈ S

lemma lattice_add {u v : Fin 6 → ℝ} (hu : u ∈ Icosahedral.lattice)
    (hv : v ∈ Icosahedral.lattice) : u + v ∈ Icosahedral.lattice := by
  obtain ⟨m, rfl⟩ := hu
  obtain ⟨n, rfl⟩ := hv
  refine ⟨m + n, ?_⟩
  funext j
  simp [add_mul, Finset.sum_add_distrib]

lemma lattice_neg {v : Fin 6 → ℝ} (hv : v ∈ Icosahedral.lattice) : -v ∈ Icosahedral.lattice := by
  obtain ⟨n, rfl⟩ := hv
  refine ⟨-n, ?_⟩
  funext j
  simp [Finset.sum_neg_distrib]

lemma lattice_sub {u v : Fin 6 → ℝ} (hu : u ∈ Icosahedral.lattice)
    (hv : v ∈ Icosahedral.lattice) : u - v ∈ Icosahedral.lattice := by
  rw [sub_eq_add_neg]; exact lattice_add hu (lattice_neg hv)

/-- **Whole and periodic one rung up.** Every lattice vector is a period of the lattice. -/
theorem lattice_periodic {v : Fin 6 → ℝ} (hv : v ∈ Icosahedral.lattice) :
    IsPeriod Icosahedral.lattice v := fun x =>
  ⟨fun hx => lattice_add hx hv, fun hx => by simpa using lattice_sub hx hv⟩

/-- Each point of the pattern is the shadow of exactly one lattice point. -/
theorem unique_lift (W : Set (Fin 3 → ℝ)) {x : Fin 3 → ℝ} (hx : x ∈ pattern W) :
    ∃! v : Fin 6 → ℝ, v ∈ Icosahedral.lattice ∧ parProj v = x := by
  obtain ⟨v, hv, -, rfl⟩ := hx
  exact ⟨v, ⟨hv, rfl⟩, fun u hu => parProj_injOn_lattice hu.1 hv hu.2⟩

/-- **Never-repeating on this rung.** A nonempty pattern with a bounded window has no period but 0. -/
theorem pattern_never_repeats {W : Set (Fin 3 → ℝ)} (hW : Bornology.IsBounded W)
    (hne : (pattern W).Nonempty) {t : Fin 3 → ℝ} (ht : IsPeriod (pattern W) t) : t = 0 := by
  obtain ⟨x, hx⟩ := hne
  -- Every `x + n t` is in the pattern.
  have hstep : ∀ n : ℕ, x + (n : ℝ) • t ∈ pattern W := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have := (ht _).1 ih
      have e : x + (n : ℝ) • t + t = x + ((n + 1 : ℕ) : ℝ) • t := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rwa [e] at this
  obtain ⟨v, hv, hvW, hvx⟩ := hx
  obtain ⟨u, hu, huW, hux⟩ := hstep 1
  -- `t` is the shadow of the lattice vector `d = u - v`.
  set d : Fin 6 → ℝ := u - v with hd
  have hdL : d ∈ Icosahedral.lattice := lattice_sub hu hv
  have hdt : parProj d = t := by
    have h1 : parProj d = parProj u - parProj v := by funext k; simp [parProj, hd]
    rw [h1, hux, hvx]; simp
  -- The lift of `x + n t` is `v + n d`, so all the points `perp v + n perp d` lie in `W`.
  have hnd : ∀ n : ℕ, (n : ℝ) • d ∈ Icosahedral.lattice := by
    intro n
    induction n with
    | zero => exact ⟨0, by funext j; simp⟩
    | succ n ih =>
      have := lattice_add ih hdL
      have e : ((n : ℝ) • d + d) = ((n + 1 : ℕ) : ℝ) • d := by push_cast; rw [add_smul, one_smul]
      rwa [e] at this
  have hin : ∀ n : ℕ, perpProj v + (n : ℝ) • perpProj d ∈ W := by
    intro n
    obtain ⟨w, hw, hwW, hwx⟩ := hstep n
    have hvn : v + (n : ℝ) • d ∈ Icosahedral.lattice := lattice_add hv (hnd n)
    have hs : parProj (v + (n : ℝ) • d) = x + (n : ℝ) • t := by
      rw [← hvx, ← hdt]; funext k; simp [parProj]
    have hwe : w = v + (n : ℝ) • d := parProj_injOn_lattice hw hvn (hwx.trans hs.symm)
    have : perpProj w = perpProj v + (n : ℝ) • perpProj d := by
      rw [hwe]; funext k; simp [perpProj]
    rwa [this] at hwW
  -- A bounded window can't hold them all unless `perp d = 0`.
  have hperp : perpProj d = 0 := by
    by_contra hne0
    obtain ⟨R, hR⟩ := hW.exists_norm_le
    have hpos : 0 < ‖perpProj d‖ := norm_pos_iff.2 hne0
    obtain ⟨n, hn⟩ := exists_nat_gt ((R + ‖perpProj v‖) / ‖perpProj d‖)
    have h1 := hR _ (hin n)
    have h2 : (n : ℝ) * ‖perpProj d‖ ≤ ‖perpProj v + (n : ℝ) • perpProj d‖ + ‖perpProj v‖ := by
      have := norm_sub_le (perpProj v + (n : ℝ) • perpProj d) (perpProj v)
      rw [add_sub_cancel_left, norm_smul, Real.norm_natCast] at this
      exact this
    rw [div_lt_iff₀ hpos] at hn
    linarith
  -- So `d = 0`, and `t` is its shadow.
  have h0 : (0 : Fin 6 → ℝ) ∈ Icosahedral.lattice := ⟨0, by funext j; simp⟩
  have hd0 : d = 0 := perpProj_injOn_lattice hdL h0 (by rw [hperp]; funext k; simp [perpProj])
  rw [← hdt, hd0]; funext k; simp [parProj]

/-- **KAL11, The Ascent.** Note L466: "What is open and never-repeating on this rung is whole and
periodic one rung up." -/
theorem ascent {W : Set (Fin 3 → ℝ)} (hW : Bornology.IsBounded W) (hne : (pattern W).Nonempty) :
    (∀ t, IsPeriod (pattern W) t → t = 0) ∧
      (∀ v ∈ Icosahedral.lattice, IsPeriod Icosahedral.lattice v) ∧
      (∀ x ∈ pattern W, ∃! v : Fin 6 → ℝ, v ∈ Icosahedral.lattice ∧ parProj v = x) :=
  ⟨fun _ ht => pattern_never_repeats hW hne ht, fun _ hv => lattice_periodic hv,
    fun _ hx => unique_lift W hx⟩

end ExistenceSystem.KAL11

end

end
