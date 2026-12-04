# mathoverflow-436946

Lean 4 formalization resolving [MathOverflow Question 436946](https://mathoverflow.net/questions/436946) (posed by Noam Nissan on December 20, 2022): whether the formal power series ring `ℚ_p[[t]]` admits a Huber (or `f`-adic) ring topology for which the coefficient inclusion `ℚ_p →+* ℚ_p[[t]]` is continuous.

## Main results

All definitions and proofs are in [`Mathoverflow436946.lean`](Mathoverflow436946.lean) (`namespace Mathoverflow436946`, 16 definitions and 25 theorems, depending only on `propext`, `Classical.choice`, and `Quot.sound`), with an accompanying paper in [`paper/mathoverflow_436946.pdf`](paper/mathoverflow_436946.pdf):

- **Automatic Tate reduction and automatic continuity** (`unit_adic_ringOfDefinition_localization`, `huber_automatic_tate_reduction`, `huber_isTateRing_of_continuous_C`, `automatic_continuous_constantCoeff`, `automatic_continuous_coeff`): every Huber (or linearly adic) ring topology on a commutative algebra over a nontrivially normed field `K` with continuous structure map is a Tate topology, and on `K[[X]]` completeness and separation force all coefficient functionals `coeff n` to be continuous.
- **Impossibility theorems** (`no_complete_huber_topology_padic`, `no_complete_huber_topology_valued`, `no_complete_linearlyAdic_topology_valued`, `no_complete_huber_topology_mvPowerSeries`, `no_complete_ultrametric_normedRing_powerSeries`, `no_huber_topology_continuous_coeff`, `no_huber_topology_term_tendsto_zero`, `no_huber_topology_partialSum_tendsto`, `productTopology_properties_and_not_huber`): for every prime `p` (and every nontrivially normed field `K` and finite nonempty variable set `σ`), `K[[X_σ]]` carries no complete separated Huber ring uniformity with continuous inclusion from `K`; on `K[[X]]`, finite generation of the ideal of definition is also unnecessary, no ring isomorphism onto a complete ultrametric normed commutative ring renders the map from `K` continuous, and no separated Huber topology with continuous `C` has continuous coefficients, vanishing terms, or convergent partial sums.
- **Three-way sharpness and sixteen-case classification** (`exists_incomplete_hausdorff_tate_huber_topology`, `nonHausdorffTopology_complete_tate_huber`, `xAdicTopology_complete_hausdorff_huber`, `discreteTopology_complete_hausdorff_huber`, `hasHuberAxioms_iff`): dropping any single one of completeness, separation, or continuity of `C` yields a Huber uniformity on `ℚ_p[[X]]` (including an incomplete separated Tate uniformity with topologically nilpotent `X` and inducing `C` constructed via a transcendence-basis weighted Gauss norm and the non-archimedean spectral norm), realizing 14 of the 16 Boolean regimes.
- **Subring boundary** (`hasWeightedCoeffDecay_subring_closure`, `intPowerSeries_pXAdic_huber_and_obstruction`, `subring_of_bounded_not_pAdic_ringOfDefinition`, `boundedPowerSeries_complete_tate_huber`, `tatePowerSeries_complete_tate_huber`, `openDiscAffinoid_complete_tate_huber`): `(p, X)`-adic and principal `(p)`-adic ring-of-definition obstructions for `ℤ_p[[X]]` and all subrings of `ℤ_p[[X]][1/p]` (including `ℤ_p⟨X⟩`), together with complete separated Tate structures on `ℤ_p[[X]][1/p]`, `ℚ_p⟨X⟩`, and `ℚ_p⟨X, X^m / p⟩` (`m ≥ 1`).

## Build and verify

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
```

Specification checking uses [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), and [`comparator.json`](comparator.json).

## License

Licensed under Apache-2.0; see [`LICENSE`](LICENSE).
