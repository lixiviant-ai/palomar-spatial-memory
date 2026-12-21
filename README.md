# Spatial Memory and Global Attraction in Complex-Balanced Reaction Networks with Immobile Species

[AIM problem 484](https://github.com/MColbrook/AIM/blob/24edaadc6bb272737d8da0745c662c992db07b22/problems/484-complex-balanced-pde-global-attractor.md) asks about attraction in the presence of boundary equilibria when every species has positive diffusivity. This paper studies what changes when some species cannot diffuse. With positive growth, a positive seed floor on a core of positive measure and the stated heat comparison, both mobile concentrations recover exponentially. The immobile catalyst retains its initial support. Under the measure hypotheses of `arbitrarily_slow`, if that support has positive measure outside the core, each prescribed positive rate tending to zero admits a seed whose L¹ error divided by that rate tends to infinity.

The main uniformity question concerns a family of preparations, each with its own target. Some reactions may be confined to regions whose volumes approach zero. Removing these regions can create conservation laws. For compatible families with a fixed mobile list and fixed ambient rates, assume late lower-tail control, the mobile Poincaré bound and the weak entropy and charge tests. Then one waiting time at each tolerance works for the whole family in entropy or L¹ exactly when the initial states and their targets asymptotically agree on those laws.

## The two extinction results

[Theorem 4.6](R4/Counterexample.lean) constructs a reflecting-interval solution from the specified initial concentrations. The proof builds the mobile component by uniform approximation with classical forced heat equations, then checks the three mass-action equations, conservation, compatibility and activation. For 0 < A ≤ 10⁻³⁰ the mobile concentration is at most 2A/(1 + A²t)^(3/4) throughout the closed interval. All species are positive for positive times on (0,1]. One reversible pair has rate A²x⁴, which vanishes at zero.

[Theorem 4.7 and Corollary 4.8](SpatialMemory/SixLimit.lean) allow constant rates and positive lower bounds for all initial concentrations. The small quantity is the resident difference. A thin band where that difference is small retains enough catalyst to deplete the mobile species. The proof obtains the catalyst bounds from the [resident equations](SpatialMemory/ResidentClock.lean), controls the [return of material](SpatialMemory/Return.lean) before and after the switch and [continues the solution](SpatialMemory/SixFlow.lean). An intermediate value argument constructs a [uniformly positive compatible equilibrium](SpatialMemory/SixTarget.lean).

[SixInterval](SpatialMemory/SixInterval.lean) verifies the band-volume assumption for the smooth difference a(x) = x² on the unit interval and applies the extinction theorem in that case.

The comparison assumes k ≥ 2, n ≥ k + 6, 2k ≤ 3m, θ ≥ 3k/4 and L ≥ 3k. For all sufficiently small h > 0 the set where h ≤ a ≤ 2h must have measure at least ρh^(k − θ) for some fixed ρ > 0. First take K sufficiently large. For each predicate P satisfying `LocalTheory`, the result holds for all sufficiently small positive A. The lower bound at time zero can depend on A.

The six-species theorem uses shifted time T = 1 + t. Its five variables b, c, e, y, z give physical concentrations (Ab, Ay, z, A²c, A²e, A²(e+a)) in paper order. `Flow` records regularity, positivity, resident equations, the mobile mean identity, a mean-free heat estimate and a continuation alternative. The theorem yields a global flow satisfying an arbitrary supplied predicate P. Even a predicate that is always true is allowed. To obtain a classical PDE solution, choose P to enforce the mobile equation and Neumann boundary conditions and prove `LocalTheory` for that choice, including finite-horizon dependence at zero amplitude. The proof chooses a late threshold before the early-time prefactor, then makes the amplitude small. The constants in the mobile bound can depend on the preparation.

## Comparison and supporting proofs

For `emerging_charges`, fix a preparation and a test weight that is constant across cells in each mobile coordinate. On every [0,t] the signed reaction flux paired with that weight must be spatially integrable for almost every time. Its spatial average must be integrable in time on the same window. Spatial slice measurability alone gives no such time guarantee. Compatibility gives integrable endpoint pairings. The [extension without a common ceiling](SpatialMemory/ReturnMixLeak.lean) imposes the same conditions on each tested subinterval of length at most one.

For each admissible cutoff and test window, `descending_orders` and `ordered_cuts` require the tested flux to be spatially integrable for almost every time and its spatial integral to be integrable in time. Thus a spatial flux proportional to 1/x on (0,1] cannot qualify by taking its Bochner integral to be zero.

[Solution](Solution.lean) proves the 30 compared theorems in `SpatialMemory.Article`. The Mathlib-only [Challenge](Challenge.lean) has one deliberate placeholder per statement. All supporting proofs are included in the library. The table identifies the main inputs to each comparison.

| Paper | Compared declarations and conclusions | Inputs and scope |
| --- | --- | --- |
| [1.1](SpatialMemory/SupportField.lean) | `siphon_support` derives invariance from the mass-action field. `core_decay` gives exponential energy decay. | Bounded trajectories, the immobile equations and a differential energy inequality. |
| [1.2](SpatialMemory/Mobile.lean) | `cycle_recovery`, `moment_limit`, `arbitrarily_slow` give exponential mobile estimates and finite-moment catalyst convergence with arbitrarily slow L1 recovery. | Box-valued Duhamel equations with a minorized heat law with integrable lag weights and a positive core. The slow example needs positive volume outside the core, null singletons and the stated topological hypotheses. |
| [2.1](SpatialMemory/SelectionReaction.lean) and [equation (3)](SpatialMemory/EntropyBudget.lean) | `select_equilibrium` proves uniqueness, stationarity and constrained minimization. `entropy_budget` proves time integrability and the dissipation inequality even from time zero. | Active lists, bounded positive compatible witness, complex balance, regularized weak chain rule. The bound for a target may depend on the preparation. |
| [2.2](SpatialMemory/NecessityRoot.lean) | `seeding_iff` characterizes activation by the two seeding tests. | A weak mass test, measurable rates and delayed initial-value and source comparisons. |
| [3.1](SpatialMemory/Criterion.lean) | `emerging_charges` proves both equivalences under late lower-tail control. | Fixed mobile list, fixed ambient rates, compatible representatives, weak entropy and charge tests with integrable flux, and mobile Poincaré. Whole lifts use the maximum norm. L1 integrates the sum of absolute coordinate errors. |
| [4.1–4.2](SpatialMemory/Persistence.lean) | `uniform_restart` and `persistence_iff` reduce late control to mobile persistence. | Projected fixed-start permanence and heat comparison. |
| [4.5](SpatialMemory/ReturnSiphon.lean) | `spatial_siphon` separates positive compatibility from a conservation law on missing coordinates. | Finite patterns, positive piece weights and local reaction subspaces. |
| [4.6](R4/Counterexample.lean) | `interval_extinction` constructs the counterexample. | Positive amplitude at most 10⁻³⁰. |
| [4.7–4.8](SpatialMemory/SixLimit.lean) | `constant_extinction` gives uniform decay and a positive compatible equilibrium. | The band-volume law, order conditions and classical inputs above. |
| [5.1–5.2](SpatialMemory/TransferLayers.lean) | `descending_orders` proves late control by induction. `selected_restart` restarts with a tested set of active pairs. | Scalar truncation with integrable tested flux, higher-order heat comparison and uniform shifted comparison, respectively. |
| [5.4](SpatialMemory/Strengthened.lean) | `ordered_cuts` gives late lower-tail control for a general field. | Integrated deficit with integrable tested cut flux and heat comparison. |
| [5.5](SpatialMemory/ResidentMatrix.lean) | `matrix_criterion` characterizes the uniform joint distance estimate by local and reduced matrix tests. | Bounded measurable maps on finite-dimensional real inner-product spaces and an atomless probability space as specified. |
| [6.1](SpatialMemory/PlacementRoot.lean) | `placement_neumann_array`, `placement_root_exists`, `placement_neumann_design`, `placement_optimal_sequence`, `placement_correction` give attained extrema, uniqueness at the maximum, a design test and a uniform error bound. | Positive one-dimensional Neumann modes with patch and gap lengths, positive loading and coverage strictly between zero and one. |
| [6.2](SpatialMemory/MultiImpulse.lean) | `subdivision` bounds the spectral deficit. | The variational and cell estimates. The library derives the cell discrepancy on a finite partition. |
| [7.1](SpatialMemory/ProjectionAmbient.lean) | `ambient_limit`, `two_orders`, `free_heat` give the sharp family envelope, the first two possible orders and equal-diffusivity cancellation. | Compact form and spectral data, restriction and Poisson identities, a continuous ball-volume function and the positive-time diffusion domain. The supremum is over positive-volume measurable layouts in the symmetric norm. |
| [7.2](SpatialMemory/MultiExpansion.lean) | `grouped_cancellation`, `projection_step` and `layout_limit` give the algebraic tests and optimization step. | The last comparison starts from a uniform approximation. The library derives an expansion from explicit spectral inputs. |

## Further library results

* [ReturnCore](SpatialMemory/ReturnCore.lean) proves the vector observability estimate using Poincaré and the reaction inequality. [SupportField](SpatialMemory/SupportField.lean) also treats the encounter delay in Example 2.3.
* [ReturnMix](SpatialMemory/ReturnMix.lean), [ReturnMixRoots](SpatialMemory/ReturnMixRoots.lean) and [ReturnMixLeak](SpatialMemory/ReturnMixLeak.lean) treat the uniformly integrable extension, including the early time slice, square-root estimate and small-volume drift.
* [FixedClass](SpatialMemory/FixedClass.lean) and [ReturnPersistence](SpatialMemory/ReturnPersistence.lean) treat a fixed-class entropy test and the boundary-law exclusion. The latter uses compact marks, local inventories, a compatible positive target and the zero-loss edge test.
* [ReturnTransfer](SpatialMemory/ReturnTransfer.lean) derives the transfer comparison from the vertex equations, weak truncation and rectangle comparison. [ResidentMatrixEntropy](SpatialMemory/ResidentMatrixEntropy.lean) relates the matrix tests to entropy under explicit box and admissible perturbation hypotheses. The application must supply admissibility and domination of the flux derivatives.
* [TransferPhysical](SpatialMemory/TransferPhysical.lean) treats the grounded cut criterion and decay estimate. [MultiMembrane](SpatialMemory/MultiMembrane.lean) uses a trace bound to pass from bulk diffusion to the membrane.
* [MultiLayout](SpatialMemory/MultiLayout.lean) selects shrinking patches. [MultiBootstrap](SpatialMemory/MultiBootstrap.lean) proves a global bootstrap from a continuation alternative, Duhamel inequalities, kernel estimates and a smoothness bound for the nonlinear forcing. [MultiExpansion](SpatialMemory/MultiExpansion.lean) derives the impulse limit from the corresponding envelopes and spectral estimates. These are separate implications. The library uses standard analytic inputs for the Laplacian, the Poisson equation and the heat propagator.

## Verification

Use the pinned Lean 4.35.0 toolchain and Mathlib revision. From the repository root, with Lean, Lake and Python 3 available, run

```sh
lake exe cache get
lake build SpatialMemory Solution
lake build Challenge
python scripts/check_palomar_surface.py
```

[SharedTests](SpatialMemory/SharedTests.lean) keeps the interval, inventory and decay definitions in the same declaration order as the Challenge. The generator reads these definitions directly from the library.

The comparison configuration is [comparator.json](comparator.json). The [statement map](formalization.yaml) includes one informal account per theorem. To regenerate both comparison files, run `python scripts/generate_challenge.py` followed by `python scripts/generate_solution.py`. The checker verifies the inventory, statements, proof source restrictions and transitive axiom dependencies. Only propositional extensionality, classical choice and the quotient principle are permitted.

## Credits and review

The author directed the research and identified Gemini Neon and GPT Astra 6.3 as the main AI tools. OpenAI Codex assisted with mathematical development, numerical checks, Lean proofs and manuscript preparation. The review is self-assessed. No independent human review is claimed.

[SelectionLocal](SpatialMemory/SelectionLocal.lean) adapts finite-dimensional arguments from the [spatial relaxation formalization](https://github.com/lixiviant-ai/palomar-spatial-uniform-relaxation/tree/ea1a68548503c881d15778604a70408075cbcc3a) under the [Apache 2.0 license](LICENSE). The [registered companion proof](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000263&version=1) covers positive diffusion. The [endotactic permanence result](https://palomar-registry.org/entry?id=PALOMAR-2026-10-09-000015&version=1) supplies the external permanence input.
