module

public import ExistenceSystem.Lucas
public import ExistenceSystem.Quadratic
public import ExistenceSystem.Icosahedral
public import ExistenceSystem.IcosahedralRep
public import ExistenceSystem.Landau
public import ExistenceSystem.EulerLagrange
public import ExistenceSystem.TheThing
public import ExistenceSystem.Summit
public import ExistenceSystem.SummitHalfPlane
public import ExistenceSystem.SummitStrip
public import ExistenceSystem.SummitFrontiers
public import ExistenceSystem.NearAdmissibility
public import ExistenceSystem.ShadowProposition
public import ExistenceSystem.LengthJudgement

public import ExistenceSystem.KAL1
public import ExistenceSystem.KAL2
public import ExistenceSystem.KAL3
public import ExistenceSystem.KAL4
public import ExistenceSystem.KAL5
public import ExistenceSystem.KAL6
public import ExistenceSystem.KAL7
public import ExistenceSystem.KAL8
public import ExistenceSystem.KAL9
public import ExistenceSystem.KAL10
public import ExistenceSystem.KAL11
public import ExistenceSystem.KAL12
public import ExistenceSystem.KAL13
public import ExistenceSystem.KAL14
public import ExistenceSystem.KAL15
public import ExistenceSystem.KAL16
public import ExistenceSystem.SplittingExists
public import ExistenceSystem.KAL17
public import ExistenceSystem.KAL18
public import ExistenceSystem.KAL19
public import ExistenceSystem.KAL20
public import ExistenceSystem.KAL21
public import ExistenceSystem.KAL22
public import ExistenceSystem.KAL23
public import ExistenceSystem.KAL24
public import ExistenceSystem.KAL25
public import ExistenceSystem.KAL26
public import ExistenceSystem.KAL27

/-!
# Arithmetic of ℚ(√−5) and the numbered results of Kari A Light

All mathematics: Kari A Light.

Start with `TheThing.classNumber_eq_two` and `Summit.splitting_of_χ`. The latter
determines the prime-power coefficients used in `Summit.dedekindZeta_factorization`
for `1 < Re s`. See `Summit.stripZeroFree_iff` and `Summit.rh_one_piece_strip` for
the role of the strip hypothesis. `LengthJudgement.agreement` and
`LengthJudgement.quadrant_reads_form` connect character signs to quadratic forms.

## KAL index

The numbering follows Kari A Light’s Note. The 27 KAL modules keep its numbers; the Note writes KL1 for KAL1.

* `KAL1`  For n ≥ 2 the positive root of xⁿ = x + 1 is unique and decreases to 1 as n grows.
* `KAL2`  Every rational polynomial vanishing at φ is divisible by X² − X − 1.
* `KAL3`  For r > 0 the quartic potential has exactly two minima, at ±√r.
* `KAL4`  Irrationality rules out integer relations with 1 but does not guarantee a quadratic lift.
* `KAL5`  No three distinct signed star vectors sum to zero. The two second-shell lengths have ratio φ.
* `KAL6`  A monomial with index sum zero is constant under uniform perpendicular shifts.
* `KAL7`  For a differentiable energy, invariance along a subspace forces the mixed Hessian block to vanish.
* `KAL8`  All shifts along a symmetry subspace minimize the restricted energy. A linear bias separates the quartic wells.
* `KAL9`  Nonnegative mobility gives energy dissipation. With the mean derivative formula, equal endpoint stresses conserve the mean.
* `KAL10`  For symmetric mobility, a translation symmetry along an eigenvector gives a conserved coordinate.
* `KAL11`  The Ascent is a structural method in the Note (pentagon, icosahedron and dodecahedron, then the six-dimensional lattice). The theorem proves the key sentence at L466, “What is open and never-repeating on this rung is whole and periodic one rung up.” It does not prove the whole path.
* `KAL12`  A positive residual is free and a zero residual is bound.
* `KAL13`  Multiplication by φ⁻³ preserves strict positivity at every finite iteration.
* `KAL14`  The residual map has a unique fixed point at zero and the iterates converge to it.
* `KAL15`  The two shifted conjugate terms mφ − δ and m(1 − φ) + δ sum to m.
* `KAL16`  Four perfect ideals of ℤ[φ] form two conjugate pairs.
* `KAL17`  The assumed block implications and character identities give one scalar per summand.
* `KAL18`  φⁿ + (1 − φ)ⁿ is the Lucas number Lₙ. The second summand tends to zero.
* `KAL19`  Equal patch frequencies give equal energy densities for every finite-range interaction.
* `KAL20`  The six star vectors are independent over ℤ. Physical projection is injective on the lattice.
* `KAL21`  A lattice sum vanishes exactly when either projection vanishes.
* `KAL22`  A monomial phase is trivial under all translations exactly when the index sum vanishes.
* `KAL23`  Both character indicators equal 1. The two-rate conclusion uses block and positivity hypotheses.
* `KAL24`  For gradient-only dependence the one-variable Euler–Lagrange expression is a negative derivative.
* `KAL25`  In the wall model, enough steps bound the barrier independently of system size.
* `KAL26`  The assumed second moments give a mean-square displacement proportional to time.
* `KAL27`  Conjugation on ℚ(√5) fixes ℚ and negates the trace-zero line.
-/
