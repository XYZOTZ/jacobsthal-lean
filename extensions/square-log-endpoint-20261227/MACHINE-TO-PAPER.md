# Machine-to-paper audit map — Jacobsthal square-log endpoint

Scope: the theorem proved is (1882), not the full two-sided (1879) and not the independent sparse-progression upper branch (1877)/(1881). The actual coefficient C* is strictly between 1.4994651597155250443 and 1.4994651597155250444. We state the exact machine theorem for every fixed real c less than the printed decimal. The decimal is rounded DOWN, not an approximation used as a proof. No claim at C=C*, and no optimal-order or fixed power k^{2−ε} claim.

Original source: the public preprint manuscript at [v1.1.0-pre.1](https://github.com/XYZOTZ/jacobsthal-lean/tree/4769ea20375717d7299bc4bfac12e0b9d0b8515a/extensions/logarithmic-savings-20261222/manuscript), especially 169-square.md through 177-stops.md. The local archival files were compared byte-for-byte with that commit. The pinned upstream mathematical development is [OpenAI Math d8a83e95](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Jacobsthal). All paths in the map are relative to the independent endpoint extension. Intermediate statements explicitly retain their local geometry/scale hypotheses; the last theorem discharges them, rather than assuming the paper's full conclusions.

The first column is a paper-navigation label, not a claim that every nearby equation was proved independently or that a module is a verbatim transcription. In particular (1963) has a different proved analytic route. Exact Lean statements are appended to this map automatically from the frozen source; the signed scopes in those declarations control any prose summary. 


| Paper location | Module | Main declarations | Meaning/route |
|---|---|---|---|
| §169, (1882), coefficient | [`DayCriticalDecimal`](DotJac20261227/DayCriticalDecimal.lean) | `critical_decimal_interval` | Strict rational decimal enclosure for the analytic constant C*. Numerical certificate, not floating-point evidence. |
| §170, (1890), two endpoints | [`MorningMertens1890`](DotJac20261227/MorningMertens1890.lean) | `strict_closed_power` | Uniform true closed and strict prime Euler products at moving endpoints; arbitrary fixed log power accuracy. |
| §170, (1890), actual cells | [`MorningBetaMesh170`](DotJac20261227/MorningBetaMesh170.lean) | `uniform_indexed_cell`, `root_first_cell` | Cell representative and actual prime in the literal equal-log grid produce even and odd retained bounds, including root strictness. |
| §170, (1891) | [`CloudWholeTracking170`](DotJac20261227/CloudWholeTracking170.lean) | `tracking_whole_tree` | True selected primes, signed state and actual progression length tracking; no restriction to a short path. |
| §170, (1891), outer low | [`DayLiteralTracking1951`](DotJac20261227/DayLiteralTracking1951.lean) | `actual_outer_low_tracking` | Actual low node, true cofactor and physical radius relation. |
| §170, (1893), signed tree | [`DayOuter1893`](DotJac20261227/DayOuter1893.lean) | `real_recursion` | Exact finite recursion with signed actual counts, rather than an assumed abstract tree identity. |
| §170, (1893),(1896) | [`DayScheduledOuter170`](DotJac20261227/DayScheduledOuter170.lean) | `scheduled_bound` | Real finite stopped-tree inequality under local bounds. |
| §170, (1894)-(1895) | [`CloudCanonicalHighVisitedLoss170`](DotJac20261227/CloudCanonicalHighVisitedLoss170.lean) | `actual_high_budget` | Aggregate actual high-R loss on the source mesh is at most B⁻², not conditional on a pointwise error input. |
| §170, (1893)-(1898) | [`DayLossPartition170`](DotJac20261227/DayLossPartition170.lean) | `actual_loss_budget` | Actual state weights and nonnegative defects; finite mass partition. |
| §171, (1905), speed | [`Eq1905Calibration`](DotJac20261227/Eq1905Calibration.lean) | `drift_exact`, `equation1905_calibrated_q` | Invariant mean drift exactly μ=(4E²−4E−1)/(4E²+1)=1/(2C*); bad probability ≤v⁻¹⁵ uniformly over initial raw history and all windows. |
| §172, (1906) and (1911) | [`Eq1911AllTerminal`](DotJac20261227/Eq1911AllTerminal.lean) | `actual_terminal_products_sum` | All distinct short endpoint paths in actual cells, a single integrated whole-path bound, not a per-length overcount. |
| §172, (1907) | [`Eq1907LongWeights`](DotJac20261227/Eq1907LongWeights.lean) | `actual_long_visited` | Real selected-prime family of long visits: bound ≤w⁻¹⁰⁰, from finite tilted powerset and actual harmonic prime totals. |
| §172, (1908)-(1909) | [`Eq1909RepeatedWeights`](DotJac20261227/Eq1909RepeatedWeights.lean) | `actual_repeated_visited` | Real repeated-cell marked pair mass and uniform PNT bin cap; handles both outer and inner cutoffs. |
| §172, (1911) | [`EqCanonical1911OuterWhole`](DotJac20261227/EqCanonical1911OuterWhole.lean) | `actual_outer_low_whole` | Whole actual low outer weight ≤(3240e+7)D²v⁷/B², including long/repeated residuals. |
| §172, (1912) | [`EqCanonical1911InnerWhole`](DotJac20261227/EqCanonical1911InnerWhole.lean) | `actual_inner_low_whole` | Whole genuine inner relative weight ≤(4000e+7)v¹⁵/D²; products of newly selected primes only. |
| §172, (1912) | [`DayCanonicalActualOuterLow1912`](DotJac20261227/DayCanonicalActualOuterLow1912.lean) | `actual_outer_low_fields` | Actual outer low node supplies physical/tracked inner starting radius, cutoffs, and parity. |
| §172, (1913) | [`DayCanonicalActualDesignated1913`](DotJac20261227/DayCanonicalActualDesignated1913.lean) | `actual_designated_large` | Actual short distinct low path has a specified segment and ≫v distinct large cells. |
| §172, (1915)-(1916) | [`Eq1916FinalMiss`](DotJac20261227/Eq1916FinalMiss.lean) | `true_terminal_trace_missed` | True product-label terminal trace bad family has summed reciprocal weight ≤(D/B)²w⁻ε. |
| §172, (1916) | [`EqCanonical1916ResidualMissed`](DotJac20261227/EqCanonical1916ResidualMissed.lean) | `actual_residual_miss_weight` | Uniform actual missed-path plus long/repeat residual; q(z)v¹⁴→0. This is not yet the marked bad contribution. |
| §173, (1917)-(1922) | [`DayThinActualRetention230`](DotJac20261227/DayThinActualRetention230.lean) | `actual_retained_product_bound` | Actual retained odd/even root thresholds and literal product bound for all source test paths. |
| §173, (1922) / Lemma 230 | [`DayThinTestingTotal230`](DotJac20261227/DayThinTestingTotal230.lean) | `actual_truncation_little_o` | For actual root range and μλ<δ−δ²/2, total terminal mass times D²v¹² tends to zero uniformly. |
| §174, (1936)-(1937) | [`DayThinMomentRows231`](DotJac20261227/DayThinMomentRows231.lean) | `actual_reference_rows` | True W/H lists and one-step counts, reference-row identity. |
| §174, (1937) | [`DayThinSecondMoment231`](DotJac20261227/DayThinSecondMoment231.lean) | `actual_layer_1937` | Literal layer second-moment bound, including signed sums and actual W/H reference mass. |
| §174, (1938) | [`DayActualExpectedTerminal231`](DotJac20261227/DayActualExpectedTerminal231.lean) | `expected_terminal_sPrime`, `expected_terminal_total` | Exact Bernoulli expectation cancels all selected terminal-product weights over all depths. |
| §174, Lemma 231 | [`DayThinIntegrated231`](DotJac20261227/DayThinIntegrated231.lean) | `integrated_step` | Actual integrated step after conditioning and exact finite probability. |
| §174, Lemma 231 | [`DayThinIntegratedMoment231`](DotJac20261227/DayThinIntegratedMoment231.lean) | `integrated_moment` | Integrated actual moment bound. |
| §174, Lemma 231 | [`DayThinDetection231`](DotJac20261227/DayThinDetection231.lean) | `qualified_detection` | For real negative root deviation <−1/(D²v¹²), qualified failing schemes carry at least w⁻⁶⁰ probability. |
| §174, Lemma 231 | [`DayActualSchemeMeasure231`](DotJac20261227/DayActualSchemeMeasure231.lean) | `scheme_event_mass`, `scheme_expectation` | Actual full Bernoulli samples ↔ recovered labelled schemes, exact probability normalization. |
| §174, Lemma 231 | [`DayThinSchemeDetection231`](DotJac20261227/DayThinSchemeDetection231.lean) | `effective_detection_report` | Negative real effective-residue source implies detection by the exact qualified report predicate. |
| §175, (1939)-(1945) | [`DayMovingPopulationUniform`](DotJac20261227/DayMovingPopulationUniform.lean) | `true_column_count_all`, `original_variance_all`, `original_H_moment_local_all`, `independent_bad_all` | Critical moving quantifiers: eventual w threshold before all finite population/test families, true moment conditions. Original pointwise finite theorem was not enough. |
| §175, (1946) | [`DayMovingPopulationTransfer`](DotJac20261227/DayMovingPopulationTransfer.lean) | `actual_approx_bad_all`, `actual_deviation_all` | Uniform moving-population approximation and actual large-height deviation, not fixed finite family. |
| §175, (1946), small height | [`Eq1946SmallPrimeBad`](DotJac20261227/Eq1946SmallPrimeBad.lean) | `actual_small_bad_all` | Joint W/H actual prime-bin law with literal width between ξ/3 and 1; genuine Brun–Titchmarsh input from pinned PrimeFibreBrunBound. |
| §175-176, both height | [`Eq1946ActualCombined`](DotJac20261227/Eq1946ActualCombined.lean) | `actual_both_height_bad_all` | One literal actual residue law for both large- and small-height ranges. |
| §176, Lemma 232 | [`Eq1946ActualSchemeRarity`](DotJac20261227/Eq1946ActualSchemeRarity.lean) | `actual_selected_rarity` | Actual retained test scheme and effective coefficient conditions give arbitrary εw⁻¹⁵⁰ rarity, real harmonic mass. |
| §176, Lemma 232 | [`Eq1946ActualSchemeDetection`](DotJac20261227/Eq1946ActualSchemeDetection.lean) | `actual_detected_label` | Qualified scheme detection with lower probability w⁻⁶⁰ gives actual bad label rarity. |
| §176, (1949) | [`Eq1946ActualSchemeNamedCell`](DotJac20261227/Eq1946ActualSchemeNamedCell.lean) | `named_cell_geometry` | Actual designated cell from equal-log mesh, true p population and widths, moving log R range. |
| §176, (1949) | [`Eq1946ActualSchemeCofactorGeometry`](DotJac20261227/Eq1946ActualSchemeCofactorGeometry.lean) | `actual_cofactor_box_geometry` | Exact cofactor box cardinality, product enclosures, rational table cardinal bound. |
| §176, (1949) | [`Eq1946ActualSchemeStateFields`](DotJac20261227/Eq1946ActualSchemeStateFields.lean) | `actual_marked_state_fields` | Actual marked path yields true selected p/q factorization, R and parity, Qplus≤2q. |
| §176, (1949) | [`Eq1946ActualSchemeMarkedSizeTag`](DotJac20261227/Eq1946ActualSchemeMarkedSizeTag.lean) | `actual_marked_size_tag` | Actual marked product pq≤Y, q≤Y, Rq≤Y and source tag≤log prime/v. |
| §176, (1950)-(1951) | [`DayLiteralParent1951`](DotJac20261227/DayLiteralParent1951.lean) | `actual_literal_parent` | Actual cofactorHit and parentSlope, exact literal inner residue map via modular identity. |
| §176, (1951) | [`DayLiteralCommon1951`](DotJac20261227/DayLiteralCommon1951.lean) | `actual_literal_deviation` | True marked local deficit >2/(D²v¹²) transfers to common-J zList negative <−1/(D²v¹²) including integer padding error, actual root thresholds. |
| §176, (1951) | [`DayLiteralParentReport1951`](DotJac20261227/DayLiteralParentReport1951.lean) | `actual_parent_detection` | True common-J deviation gives qualified parent report mass≥w⁻⁶⁰. |
| §176, (1952) | [`Eq1952ActualTable`](DotJac20261227/Eq1952ActualTable.lean) | `actual_table_card` | True thin-prime pool and rational crossing bound gives original table size ≤w⁶⁷. |
| §176, (1952) | [`DayActualRationalTable1952`](DotJac20261227/DayActualRationalTable1952.lean) | `actual_rational_list_card` | Actual rational Lean list injected into literal reduced numerator/denominator table. |
| §176, (1953)-(1954) | [`DayActualCRTGroup1953`](DotJac20261227/DayActualCRTGroup1953.lean) | `actual_group_1953`, `decoder_frozen` | Finite cofactor CRT classes, rich group and frozen literal report decoder. |
| §176, (1955) | [`DayActualSlopeRarity1955`](DotJac20261227/DayActualSlopeRarity1955.lean) | `actual_report_1955` | True prime slope CRT event gives report count ≤p/w⁴¹⁰ (stronger than the required p/w⁴⁰⁰). |
| §176, (1953),(1956) | [`DayPolynomial1953`](DotJac20261227/DayPolynomial1953.lean) | `actual_degree_polynomial` | Finite degree polynomial/sample constraints, moving parameters. |
| §176, (1953),(1956) | [`DayMovingLine1953`](DotJac20261227/DayMovingLine1953.lean) | `actual_integer_line`, `moving_collision_scalar` | Actual finite rich integer-line reduction at moving scales. |
| §176, (1953)-(1956) | [`DayRichLineFull1953`](DotJac20261227/DayRichLineFull1953.lean) | `actual_no_rich_nonstructured` | No nonstructured rich line for the true incidence and degree conditions. |
| §176, (1953)-(1956) | [`Day1953RichReportClosure`](DotJac20261227/Day1953RichReportClosure.lean) | `actual_report_contradiction` | Actual rich report counts contradiction, constructing large CRT group and its reference. |
| §176, first step Lemma 233 | [`DayFirstStructured1953`](DotJac20261227/DayFirstStructured1953.lean) | `first_structured_weight` | True nonstructured negative-deficit pairs have reciprocal weight at most w⁻⁶ of full p×q box. No report/line assumptions remain. |
| §176, (1957)-(1959) | [`Eq1946EffectiveSource`](DotJac20261227/Eq1946EffectiveSource.lean) | `effective_source_parameters`, `effective_source_height` | Effective rational cofactor reduction, integer identities, T*/H scales. |
| §176, (1958)-(1962) | [`DayFixedFraction1958`](DotJac20261227/DayFixedFraction1958.lean) | `actual_fixed_fraction_rare` | For fixed actual q/r with high T*, actual bad aligned prime bin fraction ≤w⁻⁹⁰, reciprocal weight ≤2w⁻⁹⁰. |
| §176, (1948), small T* | [`DaySmallCandidate1948`](DotJac20261227/DaySmallCandidate1948.lean) | `small_actual_candidate` | Small effective height produces an admissible reduced rational agreeing at every large-labelled selected prime. |
| §176, Lemma 233 / (1948) | [`DayFinalCandidateAggregate1948`](DotJac20261227/DayFinalCandidateAggregate1948.lean) | `actual_candidate_aggregate` | Finite candidate table ≤w⁶⁷, true uncovered reciprocal pair weight ≤(w⁻⁶+2w⁻²³) times whole box. |
| §176, Lemma 233, actual coverage | [`DayActualCandidateCoverage177`](DotJac20261227/DayActualCandidateCoverage177.lean) | `actual_candidate_coverage`, `actual_remaining_coverage_five` | Uniform actual marked box candidate table and uncovered pair weight ≤w⁻⁵; fills the previously conditional final premise. |
| §177, (1963), analytic replacement | [`FixedHalfPlaneLogDerivative`](DotJac20261227/FixedHalfPlaneLogDerivative.lean) | `fixedPlane_nonprincipal_logDerivative` | Pinned Dirichlet L-function nonvanishing to the right of 7/8; uniform nonprincipal logarithmic derivative from fixed-half-plane disk. |
| §177, (1963), analytic replacement | [`FixedHalfPlaneAP`](DotJac20261227/FixedHalfPlaneAP.lean) | `fixedPlane_residueTheta_error` | Fixed contour 15/16 and de-smoothing yields uniform θ(X;q,a) error O(X^(31/32) log³(qX)); all q≥1 and reduced residue classes. |
| §177, (1963), analytic replacement | [`FixedHalfPlaneEq1963Sum`](DotJac20261227/FixedHalfPlaneEq1963Sum.lean) | `fixedPlane_eq1963_actual_sum` | True log-weighted primes in source short interval [X−h,X], relative error ≤w⁻ᴬ under α₂<α₃ and source scales. Replaces Granville/Thorner–Zaman AP argument; no zero-density assumption. |
| §177, (1965) | [`PrimeSieveAsymptotic177`](DotJac20261227/PrimeSieveAsymptotic177.lean) | `uniform_prime_sieve_lower` | Actual weighted forbidden-class survivor estimate in source moving prime subsegment with reduced residues. |
| §177, (1965) | [`StopActualSubsegment177`](DotJac20261227/StopActualSubsegment177.lean) | `uniform_actual_subsegment` | Actual prime subsegment count lower constant 0.42 (stronger than 0.39 manuscript target) under explicitly verified scales. |
| §177, (1965) | [`StopUpperOriginal177`](DotJac20261227/StopUpperOriginal177.lean) | `uniform_original_actualT_upper` | True integer set T count upper 2× normalized size, no AP conditional hypothesis. |
| §177, (1969) | [`MorningStopCertifiedGroup177`](DotJac20261227/MorningStopCertifiedGroup177.lean) | `actual_record_group` | Actual first-record/first-stop fibers, recomputing true replacement β and radius; lower .2988 and signed margin .0388. |
| §177, (1969) | [`CloudCanonicalStopScore177`](DotJac20261227/CloudCanonicalStopScore177.lean) | `actual_stop_budget` | Whole stopped actual signed score nonnegative. |
| §177.4, record exceptions | [`CloudActualRecordSuppression177`](DotJac20261227/CloudActualRecordSuppression177.lean) | `actual_noRecord_box`, `actual_wrongRecord_box` | True large cell sampling: no-record bound (w⁻¹⁵⁰+.941^n) and earlier wrong record n|T|w⁻³⁰⁰ times whole box weight. |
| §177.4, weighted actual boxes | [`Eq1946ActualSchemeCoveredBox`](DotJac20261227/Eq1946ActualSchemeCoveredBox.lean) | `actual_covered_box_rate` | Actual marked product weight, no-record/wrong-record/candidate coverage transfer. |
| §177.4, final marked mass | [`Eq1946ActualSchemeCandidateFive`](DotJac20261227/Eq1946ActualSchemeCandidateFive.lean) | `marked_budget_of_coverage_five` | From actual w⁻⁵ candidate coverage, marked mass has q(z)v¹⁴→0; no new analytic hypothesis. |
| §169-170, (1898)-(1899) | [`DayFinalComparison226`](DotJac20261227/DayFinalComparison226.lean) | `actual_lower_of_1898_1899` | One-sided derivative comparison at 2 for actual lower reference, normalized Mertens gain. |
| §169-170, actual final lower path | [`DayCanonicalFinalCore177`](DotJac20261227/DayCanonicalFinalCore177.lean) | `h_of_actual_three_budgets` | Five realized budgets organized into whole low weight, bad weight and pointwise defect; source scales transfer to maximal h(k). |
| §169-170, final scale choice | [`DayCanonicalSourceParametersFinal177`](DotJac20261227/DayCanonicalSourceParametersFinal177.lean) | `source_scale_choice` | Choose δ,λ and stop-band exponents from C<C* and drift slack. |
| §169, (1882), final all-C | [`Eq1946ActualSchemeAllC`](DotJac20261227/Eq1946ActualSchemeAllC.lean) | `below_decimal_of_coverage_five` | Extends positive-C endpoint transfer to all real C below decimal cutoff. |
| §169, (1882), unconditional | [`DayActualCandidateCoverage177`](DotJac20261227/DayActualCandidateCoverage177.lean) | `actual_global_decimal` | Actual CandidateCoverageFive proved, so final theorem for every fixed real c<1.4994651597155250443 without any other mathematical hypothesis. |


## How the final proof fits together

1. Choose 0<c<d<λ<C* and δ, ordered stop-band exponents so μλ<δ−δ²/2. The original real prime sets and signed outer tree are literal, not model assumptions.
2. Sum the high-R budget and actual stopped-node nonnegative score separately. At low R, expand the real no-stop inner tree, giving the uniform pointwise defect O(v¹⁵/D²) and whole low mass O(D²v⁷/B²).
3. For a large low-root deficit, (1922) makes the terminal truncation negligible and the exact layer moment/terminal expectation forces a qualified report with mass at least w⁻⁶⁰. Small/large effective heights both have uniform rarity: all populations may vary with the scale. 
4. At a designated actual cell, use true common-J padding, CRT rich-group argument, finite rational table cardinal bound, fixed-fraction high-height rarity and small-height admissibility. The exceptional reciprocal weight is at most w⁻⁵ times the full box, with the actual first-record and wrong-record errors.
5. Transport those boxes, including the missed, repeated and long paths, to actual visits. The residual q(z) satisfies q(z)v¹⁴→0. The true stopped-group lower margin handles retained branches: its analytic input is the fixed-half-plane prime progression theorem, not an unproved citation.
6. The exact lower comparison gives positive survivors on the square-critical scale; the maximal Jacobsthal transfer then proves (1882). For nonpositive c the monotone scale comparison gives the same conclusion. No auxiliary estimate remains a hypothesis of the final declaration.

## Prior work and attribution

- OpenAI, *A quadratic bound for Jacobsthal’s function*, [exact pinned Lean development](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Jacobsthal). This is a key reused analytic/sieve infrastructure, not an independent recreation.
- Rahil Banthia, *A logarithmic gain for unrestricted prime coverings*, December 4, 2026, [author's public repository and original result](https://github.com/anotb/erdos-687-log-gain), [Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000091). The fixed 1/8 logarithmic gain precedes the present formal endpoint. The author also reports quantitative survivor work dated December 21.
- Hoonseok Yoon, *Arbitrary logarithmic savings for prime coverings and Jacobsthal's function*, December 18, 2026, [Zenodo DOI](https://doi.org/10.5281/zenodo.25373124), [aiXiv record](https://aixiv.online/abs/2612.07162). The pinned author [Lean source](https://github.com/hoonseokyoon/prime-coverings/blob/169633a04d66f84de6bec4fbcf1285be6b6850ad/Solution.lean) reports fixed log-power bounds (Thm1.1) and a uniform positive survivor prefactor for each fixed A≥2 (Thm1.2), with growing-exponent exploration outside formal scope. See PRIOR-WORK.md for exact quantifiers. The full PDF was not retrievable in the present source check, so exact §9–10 wording and theorem numbering have not been independently reviewed beyond that abstract. This is substantially related in method. Our stated square-log decay for h(k) dominates fixed log powers, but we make no global priority claim. No claim that either external work is refuted or superseded in every respect. In particular, the square-log asymptotic order was already reported in December 2026 (see below).
- xiao-qiu-qiu, *Jacobsthal superlogarithmic Lean*, [v2.0.0, December 15, 2026](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/releases/tag/v2.0.0), at exact commit [48cf4ec](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean/commit/48cf4ece9f334a68ddf817efcdada2e2bf14b989), reports the same square-log scale with the explicitly positive very small coefficient 2^{−10^{140}}. The present coefficient improves that explicit coefficient; it does not establish a novel asymptotic order or a world-first result.
- Rahil Banthia, December 21 quantitative survivor development, [PALOMAR-2026-12-21-000097 solution pinned at 9fa949f](https://github.com/anotb/erdos-687-palomar/blob/9fa949f377dd460c9d3e25fa50845940d933f036/Solution.lean#L72-L84), [Formal Conjectures PR 11070](https://github.com/google-deepmind/formal-conjectures/pull/11070). It reports an existential positive square-log coefficient as well as uniform arbitrary-prime survivor counts. The original quantitative paper takes c=δ/2, δ=min(1,τ/(1+2·60e log4)) with unspecified τ>0. We make no comparison against an unspecified coefficient, nor claim that the present theorem improves the survivor-count statement.
- The original preprint (169–177) is the reference for its cited external analytic arguments; the present machine proof replaces the (1963) application by actual fixed-half-plane sources. Bibliographic comparisons should not be confused with the audited Lean dependency graph.


## Exact declaration excerpts from the frozen source

### `DotJac20261227.DayCriticalDecimal.critical_decimal_interval`
Source: [`DotJac20261227/DayCriticalDecimal.lean:55`](DotJac20261227/DayCriticalDecimal.lean#L55); SHA256 `181ff4988a8775a2ae75f4a5ede61ac925d6e4c4386f23b56139fe2a394ea905`.
```lean
theorem critical_decimal_interval :
    let e := exp eulerMascheroniConstant
    1.4994651597155250443 < (4*e^2+1)/(2*(4*e^2-4*e-1)) ∧
      (4*e^2+1)/(2*(4*e^2-4*e-1)) < 1.4994651597155250444
```
### `DotJac20261227.MorningMertens1890.strict_closed_power`
Source: [`DotJac20261227/MorningMertens1890.lean:60`](DotJac20261227/MorningMertens1890.lean#L60); SHA256 `23358348bbd820d428a3e58f3e974d371fdba04c9e469fa3d2488495e32127e9`.
```lean
theorem strict_closed_power (a : ℝ) :
    ∃ P₀ : ℝ, ∀ p : ℕ, P₀≤(p:ℝ) → p.Prime →
      (log (p:ℝ))^a*|closedInv p-log (p:ℝ)|≤1 ∧
      (log (p:ℝ))^a*|strictInv p-log (p:ℝ)|≤2
```
### `DotJac20261227.MorningBetaMesh170.uniform_indexed_cell`
Source: [`DotJac20261227/MorningBetaMesh170.lean:104`](DotJac20261227/MorningBetaMesh170.lean#L104); SHA256 `80aa97386381d6dfb1ff3a8a5865d7e906b2e32167b88cd991813bcecc0e85a2`.
```lean
theorem uniform_indexed_cell {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∀ᶠ w : ℝ in atTop, ∀ (i p : ℕ) (R : ℝ),
      i<MorningEqualLogBins170.count w δ → p.Prime →
      MorningEqualLogBins170.edge w δ i<(p:ℝ) → (p:ℝ)≤MorningEqualLogBins170.edge w δ (i+1) →
      let l := log (MorningEqualLogBins170.edge w δ i)/log w
      let Γ := 1/w^10
      let y := l-Γ
      y≤ betaMinus w p ∧ (R<3*l-Γ/2 → R≤3*betaMinus w p) ∧
      (3*l-Γ/2≤R → 2*betaPlus w p≤R-y)
```
### `DotJac20261227.MorningBetaMesh170.root_first_cell`
Source: [`DotJac20261227/MorningBetaMesh170.lean:153`](DotJac20261227/MorningBetaMesh170.lean#L153); SHA256 `80aa97386381d6dfb1ff3a8a5865d7e906b2e32167b88cd991813bcecc0e85a2`.
```lean
theorem root_first_cell {Y : ℝ→ℕ} (hY : Growth Y) (lam : ℝ) :
    ∀ᶠ z : ℝ in atTop, ∀ p : ℕ, (p:ℝ)≤z →
      betaPlus (log z) p < log (Y z : ℝ)/log (log z)+lam*log (log z)
```
### `DotJac20261227.CloudWholeTracking170.tracking_whole_tree`
Source: [`DotJac20261227/CloudWholeTracking170.lean:27`](DotJac20261227/CloudWholeTracking170.lean#L27); SHA256 `e2a50311aac35e016c00447d3af53586a061656d084ce7563662a175e3320f74`.
```lean
theorem tracking_whole_tree (S:Finset ℕ) (label:ℕ→ℝ) (w Y g:ℝ)
    (hw:1000≤w) (hv:1≤Real.log w) (hY:0<Y) (hroot:Real.log Y/Real.log w+g≤3*w)
    (hR:0≤realParameter S label w Y g)
    (hpos:∀ p∈S,0<p) (hlabel:∀ p∈S,1≤label p)
    (hlo:∀ p∈S,Real.log w*label p≤Real.log (p:ℝ))
    (hhi:∀ p∈S,Real.log (p:ℝ)≤Real.log w*label p+1/w^20) :
    |realParameter S label w Y g-(Real.log (Y/((∏ p∈S,p:ℕ):ℝ))/Real.log w+g)|≤1
```
### `DotJac20261227.DayLiteralTracking1951.actual_outer_low_tracking`
Source: [`DotJac20261227/DayLiteralTracking1951.lean:24`](DotJac20261227/DayLiteralTracking1951.lean#L24); SHA256 `517aefd50e0bbe8cf7047a47ba12643b287db87df25ff9ae9dfe14fa95681682`.
```lean
theorem actual_outer_low_tracking {d lam δ : ℝ} (hd : 0< d) (hδ : 0< δ) (hδ' : δ<1)
    (hlam : 0< lam) :
    ∀ᶠ z : ℝ in atTop, ∀ stop : Stop, ∀ a ∈ outerH (Yd d z) lam z δ stop,
      let Y := Yd d z
      let w := log z
      let v := log w
      let D := w^δ
      let K := D*v^2
      let U := cutoff w δ
      let b := beta E v (Nat.primesLE ⌊U⌋₊)
      let R := outerR Y lam z δ a
      let r := log ((Y:ℝ)/(∏ p∈ a.1,(p:ℝ)))/v
      R≤ K →
      0< Y ∧ (∀ p∈ a.1,p.Prime ∧ U<(p:ℝ)) ∧
      sideMin a.2.2*b≤ R ∧ sideMin a.2.2*b≤ r ∧
      r≤2*K ∧ v^6< r ∧ (9/10:ℝ)*D≤ r+w^(-8:ℝ) ∧
      sideMin a.2.2≤(r+w^(-8:ℝ))/D ∧ |R-r|≤(lam+1)*v ∧ |R-(r+lam*v)|≤1
```
### `DotJac20261227.DayOuter1893.real_recursion`
Source: [`DotJac20261227/DayOuter1893.lean:49`](DotJac20261227/DayOuter1893.lean#L49); SHA256 `fe7c8c07d35b4c920ca5b5b14084b4646545c5f68c0048380798b918440f861d`.
```lean
theorem real_recursion (Y : ℕ) (sel low Q : Finset ℕ) (a : ℕ→ℤ) :
    node Y sel low Q a + ∑ p ∈ Q,child Y sel low Q a p = base Y sel low a
```
### `DotJac20261227.DayScheduledOuter170.scheduled_bound`
Source: [`DotJac20261227/DayScheduledOuter170.lean:91`](DotJac20261227/DayScheduledOuter170.lean#L91); SHA256 `39a554bef8bce34cf47cc959741b08d0e89deb657a433dcf7a8b9c16a1d5bed3`.
```lean
theorem scheduled_bound (Y : ℕ) (low all : Finset ℕ) (A : ℕ→ℤ) (M E v κ R₀ Γ : ℝ)
    (l : ℕ→ℝ) (stop : Stop) (hM : 0< M) (hE : 0< E) (hv : 0< v) (hk : 0≤ κ)
    (hdis : Disjoint low all) (primes : ∀ p∈ low∪all,Nat.Prime p)
    (root : beta E v (low∪all)< R₀) (cells : Cells E v Γ l low all) :
    let R := param R₀ Γ l
    let r := ref M E v κ low R
    let b := baseRef M E v κ low R
    let score := eval Y low A r b stop (keep R₀ Γ l) all.card ∅ all true
    score.1-score.2 ≤ DotJac20261227.DayOuter1893.node Y ∅ low all A-r ∅ all true
```
### `DotJac20261227.CloudCanonicalHighVisitedLoss170.actual_high_budget`
Source: [`DotJac20261227/CloudCanonicalHighVisitedLoss170.lean:73`](DotJac20261227/CloudCanonicalHighVisitedLoss170.lean#L73); SHA256 `56761ab268afadb0d61fd5d4e4c7b7f8fc14ba7f63ac48ed20690522657e693c`.
```lean
theorem actual_high_budget {d lam δ:ℝ} (hd:0<d) (hδ:0<δ) (hδ':δ<1) :
    ∀ᶠ z:ℝ in atTop,∀ (A:ℕ→ℕ) (stop:Stop),
    let Y := JacobsthalQueue.squareLength d z
    let w := Real.log z
    let v := Real.log w
    let B := rootWindow z
    let K := w^δ*v^2
    let w₀ := retained z
    let u := ⌊cutoff w δ⌋₊
    let low := u.primesLE
    let all := outer u ⌊z⌋₊
    let l := tag w δ
    let R₁ := initial Y lam z
    let R := param R₁ (1/w^10) l
    let M := (Y:ℝ)*V w₀
    let κ := endpointBeta z w₀
    let rows := keep R₁ (1/w^10) l
    let H := visit stop rows false all.card ∅ all true
    let R' := fun a:State=>R a.1 a.2.1 a.2.2
    let df := fun a:State=>localDefect Y M E v κ a.1 low a.2.1 (fun p=>(A p:ℤ)) R a.2.2
    (∑ a∈H.filter (fun a=>K<R' a),weight a.1*df a) ≤ 1/B^2
```
### `DotJac20261227.DayLossPartition170.actual_loss_budget`
Source: [`DotJac20261227/DayLossPartition170.lean:109`](DotJac20261227/DayLossPartition170.lean#L109); SHA256 `42a688f202d0a176b63ad888c35b85410c5e4494e074b5310d54b7799cf63003`.
```lean
theorem actual_loss_budget (Y : ℕ) (M E v κ R₁ Γ : ℝ) (low all : Finset ℕ)
    (A : ℕ→ℤ) (l : ℕ→ℝ) (stop : Stop) (hM : 0< M) (hpr : ∀ p∈ all,p.Prime)
    {B D K C J q extra : ℝ} (hB : 0< B) (hv : 0< v) (hD : 0< D) (hJ : 0≤ J) :
    let R := param R₁ Γ l
    let r := ref M E v κ low R
    let b := baseRef M E v κ low R
    let rows := keep R₁ Γ l
    let H := visit stop rows false all.card ∅ all true
    let R' := fun a:State=> R a.1 a.2.1 a.2.2
    let df := defect Y M E v κ low A R
    let L := (eval Y low A r b stop rows all.card ∅ all true).2/M
    (∑ a∈ H.filter (fun a=> R' a≤ K),weight a.1) ≤ C*D^2*v^7/B^2 →
    (∑ a∈ H.filter (fun a=> R' a≤ K ∧ 2/(D^2*v^12)< df a),weight a.1) ≤ q*D^2/B^2 →
    (∀ a∈ H,R' a≤ K → df a≤ J*v^15/D^2) →
    (∑ a∈ H.filter (fun a=> K< R' a),weight a.1*df a) ≤ extra/B^2 →
    0≤ L ∧ L*B^2≤2*C/v^5+J*(q*v^15)+extra
```
### `DotJac20261227.Eq1905Calibration.drift_exact`
Source: [`DotJac20261227/Eq1905Calibration.lean:172`](DotJac20261227/Eq1905Calibration.lean#L172); SHA256 `bf0b0677069dc2750d68b4fb31011ea3a470b5c25f677606880be807b507c43a`.
```lean
theorem drift_exact : Eq1905CycleTilt.drift =
    (4*(exp eulerMascheroniConstant)^2-4*exp eulerMascheroniConstant-1)/(1+4*(exp eulerMascheroniConstant)^2)
```
### `DotJac20261227.Eq1905Calibration.equation1905_calibrated_q`
Source: [`DotJac20261227/Eq1905Calibration.lean:203`](DotJac20261227/Eq1905Calibration.lean#L203); SHA256 `bf0b0677069dc2750d68b4fb31011ea3a470b5c25f677606880be807b507c43a`.
```lean
theorem equation1905_calibrated_q (ε : ℝ) (he : 0<ε) :
    ∀ᶠ v : ℝ in atTop, ∀ past : RawHistory 0,
      let N := ⌈100*v⌉₊
      (rawExtension 0 N past (⋃ a : Finset.Iic N, ⋃ b : Finset.Iic N,
        badCostWindow a b (1/(2*Cstar)) (ε*v))).toReal ≤ (v^15)⁻¹
```
### `DotJac20261227.Eq1911AllTerminal.actual_terminal_products_sum`
Source: [`DotJac20261227/Eq1911AllTerminal.lean:126`](DotJac20261227/Eq1911AllTerminal.lean#L126); SHA256 `e1950664d564835141d4563c7476e9dbe3c4d1a38491dcd04c0a860b35465f13`.
```lean
theorem actual_terminal_products_sum {δ:ℝ} (hδ:0<δ) (hδ1:δ<1) :
    ∀ᶠ w:ℝ in atTop, ∀ (R K S:ℝ) (s:State) (r:ℝ),
      0<r → r=R+w^(-8:ℝ) → K<R → 1≤S → K+w^(-8:ℝ)≤S*w^δ →
      w/Real.log w≤currentExponent (Real.log r) (s,0) →
      ((199/100:ℝ)≤ stateRatio s ∨ bit s=false) →
      let N:=⌈100*Real.log w⌉₊;
      (∑ n∈range (N+1),∑ d∈terminalProducts w (w^δ) R (w^(-10:ℝ)) K (bit s) n,1/(d:ℝ)) ≤
      Real.exp (101/w)*((4*(N:ℝ)+1)*((K+w^(-8:ℝ))/r)^2*S)
```
### `DotJac20261227.Eq1907LongWeights.actual_long_visited`
Source: [`DotJac20261227/Eq1907LongWeights.lean:151`](DotJac20261227/Eq1907LongWeights.lean#L151); SHA256 `ef70c682db5c97f96588e93381ca14c1122905614ff30699f46f9e7d1b43ffb9`.
```lean
theorem actual_long_visited :
    ∀ᶠ w:ℝ in atTop,∀a b:ℝ,1 ≤ a  →  a ≤ b  →  b ≤ w/Real.log w  → 
      ∀Q:Finset ℕ,Q⊆actualBin w a b  → 
      ∀{ι:Type} (F:Finset ι) (sel:ι → Finset ℕ),
      (∀x ∈ F,sel x⊆Q)  →  Set.InjOn sel ↑F  → 
      (∑x ∈ F.filter (fun x=>⌈100*Real.log w⌉₊ ≤ (sel x).card),rawWeight (sel x))  ≤  w^(-100:ℝ)
```
### `DotJac20261227.Eq1909RepeatedWeights.actual_repeated_visited`
Source: [`DotJac20261227/Eq1909RepeatedWeights.lean:227`](DotJac20261227/Eq1909RepeatedWeights.lean#L227); SHA256 `539a79170334be50d3ac7c06c60a760f9fcd63b1b884909b0b51b74c6d79163b`.
```lean
theorem actual_repeated_visited {δ:ℝ} (hδ:0<δ):
    ∀ᶠ w:ℝ in atTop,∀ u v:ℝ,1≤u → u≤v → v≤w/Real.log w →
      ∀Q:Finset ℕ,Q⊆actualBin w u v →
      ∀lab:ℕ→ℕ,∀a b:ℕ→ℝ,
      (∀p∈Q,(w^δ≤a (lab p) ∨ (Real.log w)^4≤a (lab p)) ∧
        a (lab p)≤b (lab p) ∧
        w^(-20:ℝ)/2≤(b (lab p)-a (lab p))*Real.log w ∧
        (b (lab p)-a (lab p))*Real.log w≤w^(-20:ℝ) ∧ b (lab p)*Real.log w≤w ∧
        p∈actualBin w (a (lab p)) (b (lab p))) →
      ∀{ι:Type} (F:Finset ι) (sel:ι→Finset ℕ),
      (∀x∈F,sel x⊆Q) → Set.InjOn sel ↑F →
      (∑x∈F.filter (fun x=>repeated lab (sel x)),rawWeight (sel x))≤6*w^(-17:ℝ)
```
### `DotJac20261227.EqCanonical1911OuterWhole.actual_outer_low_whole`
Source: [`DotJac20261227/EqCanonical1911OuterWhole.lean:60`](DotJac20261227/EqCanonical1911OuterWhole.lean#L60); SHA256 `f610f83f5ea1170c4075c3871f8fa356722b42451e9b4eef454b9566ce6f31db`.
```lean
theorem actual_outer_low_whole {d lam δ:ℝ} (hd:0<d) (hδ:0<δ) (hδ1:δ<1):
    ∀ᶠ z:ℝ in atTop,∀ stop:Stop,
      (∑a∈(outerH (Yd d z) lam z δ stop).filter
        (fun a=>outerR (Yd d z) lam z δ a≤(log z)^δ*(log (log z))^2),weight a.1)≤
      (3240*exp 1+7)*((log z)^δ)^2*(log (log z))^7/(rootWindow z)^2
```
### `DotJac20261227.EqCanonical1911InnerWhole.actual_inner_low_whole`
Source: [`DotJac20261227/EqCanonical1911InnerWhole.lean:44`](DotJac20261227/EqCanonical1911InnerWhole.lean#L44); SHA256 `524449b2eb39034b2b13b532728172aa04e0f1296f6565b8744d3191b5c7381e`.
```lean
theorem actual_inner_low_whole {δ:ℝ} (hδ:0<δ) (hδ1:δ<1):
    ∀ᶠ w:ℝ in atTop,∀ (R:ℝ) (e₀:Bool) (s₀:Finset ℕ) (fuel:ℕ),
      let v:=Real.log w
      let r:=R+w^(-8:ℝ)
      let D:=w^δ
      let Γ:=1/w^10
      let l:=innerTag w δ
      let R₀:=R+∑p∈s₀,(l p-Γ)
      let all:=outer ⌊lower w⌋₊ ⌊upper w δ⌋₊
      let rows:=keep R₀ Γ l
      let stop:Stop:=fun _ _=>false
      R>v^6 → 9/10*D≤r → (if e₀ then (199/100:ℝ)≤r/D else (99/100:ℝ)≤r/D) →
      Disjoint s₀ all →
      (∑a∈(visit stop rows false fuel s₀ all e₀).filter
        (fun a=>param R₀ Γ l a.1 a.2.1 a.2.2≤v^6),weight (a.1\s₀))≤
      (4000*Real.exp 1+7)*v^15/D^2
```
### `DotJac20261227.DayCanonicalActualOuterLow1912.actual_outer_low_fields`
Source: [`DotJac20261227/DayCanonicalActualOuterLow1912.lean:24`](DotJac20261227/DayCanonicalActualOuterLow1912.lean#L24); SHA256 `2dfc4f24022208d8fddba9c0daf02361bffddc572090ac6ea67e35c005cfaa84`.
```lean
theorem actual_outer_low_fields {d lam δ : ℝ} (hd : 0< d) (hδ : 0< δ) (hδ' : δ<1)
    (hlam : 0< lam) :
    ∀ᶠ z : ℝ in atTop, ∀ stop : Stop, ∀ a ∈ outerH (Yd d z) lam z δ stop,
      let Y := Yd d z
      let w := log z
      let v := log w
      let D := w^δ
      let K := D*v^2
      let U := cutoff w δ
      let b := beta E v (Nat.primesLE ⌊U⌋₊)
      let R := outerR Y lam z δ a
      let r := log ((Y:ℝ)/(∏ p∈ a.1,(p:ℝ)))/v
      R≤ K →
      0< Y ∧ (∀ p∈ a.1,p.Prime ∧ U<(p:ℝ)) ∧
      sideMin a.2.2*b≤ R ∧ sideMin a.2.2*b≤ r ∧
      r≤2*K ∧ v^6< r ∧ (9/10:ℝ)*D≤ r+w^(-8:ℝ) ∧
      sideMin a.2.2≤(r+w^(-8:ℝ))/D ∧ |R-r|≤(lam+1)*v
```
### `DotJac20261227.DayCanonicalActualDesignated1913.actual_designated_large`
Source: [`DotJac20261227/DayCanonicalActualDesignated1913.lean:21`](DotJac20261227/DayCanonicalActualDesignated1913.lean#L21); SHA256 `2489fc6848ebdd04bafd70ecfadb9e00ad5d069e73c605e7df9e564bca4c7120`.
```lean
theorem actual_designated_large {d lam δ α : ℝ}
    (hd : 0< d) (hδ : 0< δ) (hδα : δ< α) (hα : α<1) :
    ∃ c : ℝ,0< c ∧ ∀ᶠ z : ℝ in atTop, ∀ stop : Stop,
      ∀ a∈ shortDistinctLow (Yd d z) lam z δ stop,
      let w:=log z
      let v:=log w
      let B:=w/v
      (∃ p∈ a.1,B/(10^5*v^2)≤ tag w δ p ∧ tag w δ p≤ B/100) ∧
      c*v≤((a.1.filter fun p=> w^α≤ tag w δ p).card:ℝ) ∧
      c*v≤(((a.1.filter fun p=> w^α≤ tag w δ p).image (idx w δ)).card:ℝ)
```
### `DotJac20261227.Eq1916FinalMiss.true_terminal_trace_missed`
Source: [`DotJac20261227/Eq1916FinalMiss.lean:93`](DotJac20261227/Eq1916FinalMiss.lean#L93); SHA256 `8861c7119b28fba00f702caf55a94af77caa08a27f7aefcb36d9db50e6ca8732`.
```lean
theorem true_terminal_trace_missed {δ al bl a b c:ℝ} (hδ:0<δ) (hδal:δ<al) (halb:al<bl)
    (hba:bl<a) (hab:a<b) (hbc:b<c) (hc:c<1) :
    ∃ε:ℝ,0<ε ∧ ∀ᶠ w:ℝ in atTop,
      ∀R:ℝ,∀s:State,rootRange s → w^c ≤ R+w^(-8:ℝ) → B w/2 ≤ R+w^(-8:ℝ) → B w ≤ (R+w^(-8:ℝ))/stateRatio s → ∀ L:ℕ → Finset ℕ,
        (∀ n ≤ N w,∀d ∈ L n,
          ∃f:Fin n → ℕ,∃u:Word w (D δ w) n,∃r:ℕ → ℝ,∃e:ℕ → Bool,
            Leaf f u R (w^(-10:ℝ)) (K δ w) (w^a) (w^b) (bit s) r e ∧ d=∏j,f j) → (∑n ∈ Finset.range (N w+1),∑d ∈ L n,1/(d:ℝ)) ≤ (D δ w/B w)^2*w^(-ε)
```
### `DotJac20261227.EqCanonical1916ResidualMissed.actual_residual_miss_weight`
Source: [`DotJac20261227/EqCanonical1916ResidualMissed.lean:52`](DotJac20261227/EqCanonical1916ResidualMissed.lean#L52); SHA256 `8869ad9c39692408ed703c6d4a972c9d9a4e2c7f716bb80437e1cbaf42ba7b66`.
```lean
theorem actual_residual_miss_weight {d lam δ al bl a b c:ℝ}
    (hd:0<d) (hδ:0<δ) (hδal:δ<al) (halb:al<bl)
    (hba:bl<a) (hab:a<b) (hbc:b<c) (hc:c<1):
    ∃ q:ℝ→ℝ,(∀ᶠ z:ℝ in atTop,0≤q z) ∧
      Tendsto (fun z:ℝ=>q z*(log (log z))^14) atTop (𝓝 0) ∧
      ∀ᶠ z:ℝ in atTop,∀stop:Stop,
        (∑t∈outerResidualMissed (Yd d z) lam z δ a b stop,weight t.1)≤
          q z*((log z)^δ)^2/(rootWindow z)^2
```
### `DotJac20261227.DayThinActualRetention230.actual_retained_product_bound`
Source: [`DotJac20261227/DayThinActualRetention230.lean:54`](DotJac20261227/DayThinActualRetention230.lean#L54); SHA256 `7cb6bef2147d6f7e90472c04a45af5147bfadca6267af396a6644828bb88d53b`.
```lean
theorem actual_retained_product_bound {δ lam:ℝ} (hδ:0<δ) (hδ':δ < 1) (hlamBound:lam ≤ 3/2) :
    ∀ᶠ w:ℝ in atTop,∀ (R J:ℝ) (e₀:Bool),
      0< J → R-lam*log w-1≤ log J/log w →
      (if e₀ then 2*cutoffBeta w δ ≤  R else cutoffBeta w δ ≤  R) →
      ∀(I:List ℕ) (r b C:ℝ) (e:Bool) (p:ℕ),
      ActualWalk w δ R lam e₀ I r b C e →
      I.length <  height w →
      ¬(r ≤ 10*log w ∧ C <  lam*log w+2*parameterA w) →
      p∈testP w δ → (∀t∈I,p <  t) →
      (e=true∨3*betaMinus w p <  r) →
      ((I++[p]).map (Δ w)).prod ≤ 
        J*exp (-(log w*(parameterA w/2+(2:ℝ)/5*x w p)))
```
### `DotJac20261227.DayThinTestingTotal230.actual_truncation_little_o`
Source: [`DotJac20261227/DayThinTestingTotal230.lean:114`](DotJac20261227/DayThinTestingTotal230.lean#L114); SHA256 `3d7e38c6198989b69fefa2b115c6beddc31b021d479b9045375219ac5590d35e`.
```lean
theorem actual_truncation_little_o {δ lam:ℝ} (hδ:0 < δ) (hδ1:δ < 1)
    (hSlack:μ*lam < δ-δ^2/2) (η:ℝ) (hη:0 < η) :
    ∀ᶠ w:ℝ in atTop,∀R:ℝ,∀e₀:Bool,
      (4/5:ℝ)*w^δ ≤ R→R ≤ 2*w^δ*(log w)^2→
      (if e₀ then 2*cutoffBeta w δ ≤ R else cutoffBeta w δ ≤ R)→
      terminalMass w δ R lam e₀*(w^δ)^2*(log w)^12 ≤ η
```
### `DotJac20261227.DayThinMomentRows231.actual_reference_rows`
Source: [`DotJac20261227/DayThinMomentRows231.lean:108`](DotJac20261227/DayThinMomentRows231.lean#L108); SHA256 `7e76dfc2a21de855c5c046c1f5f1dfcf901e039c94fd08bea74ed6ffedc6925d`.
```lean
theorem actual_reference_rows {δ:ℝ} (hδ:0 < δ) (hδ':δ < 1):
    ∀ᶠ w:ℝ in atTop,∀ (R lam M:ℝ) (e₀:Bool) (L:LayerSample w) (n:ℕ),
      0  ≤  M → (if e₀ then 2*cutoffBeta w δ  ≤  R else cutoffBeta w δ  ≤  R) →
      ∀t∈testP w δ,
      0  ≤  Yref w δ R lam M e₀ L n t ∧
        Yref w δ R lam M e₀ L n t  ≤  sieveA*M*sPrime w (GAt w δ R lam e₀ L n)/(t:ℝ)
```
### `DotJac20261227.DayThinSecondMoment231.actual_layer_1937`
Source: [`DotJac20261227/DayThinSecondMoment231.lean:108`](DotJac20261227/DayThinSecondMoment231.lean#L108); SHA256 `080c08fd9631d54efc35341e3c6eb5a86c5f4b7b04d21df0722008a4f2ee04e1`.
```lean
theorem actual_layer_1937 {δ:ℝ} (hδ:0 < δ) (hδ':δ < 1):
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R lam M:ℝ) (e₀:Bool) (a:ℕ→ℤ) (L:LayerSample w) (n:ℕ) (hn:n < height w),
      0  ≤  M → (if e₀ then 2*DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R else DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R)→
      (∀i,L i⊆testP w δ)→
      (∀(i:Fin (height w)) (z:ℤ),∑p∈(L i).filter (fun p=>⌊log (x w p)⌋=z),Δ w p/(p:ℝ)  ≤  3)→
      |Wobs J w a (GAt w δ R lam e₀ L n)-M*sPrime w (GAt w δ R lam e₀ L n)|  ≤  M/w^6 →
      (∀t∈testP w δ,Hobs J w a (parents w δ R lam e₀ L n t) t (a t)  ≤  M*w^25) →
      ∑S∈(testP w δ).powerset,weight (testP w δ) (fun p=>(Δ w p)⁻¹) S*
        (Zlayer J w δ R lam M e₀ a (replaceLayer L ⟨n,hn⟩ S) (n+1))^2  ≤ 
          (12*(1+sieveA^2))*M^2*w^42
```
### `DotJac20261227.DayActualExpectedTerminal231.expected_terminal_sPrime`
Source: [`DotJac20261227/DayActualExpectedTerminal231.lean:99`](DotJac20261227/DayActualExpectedTerminal231.lean#L99); SHA256 `140a5cc44af1fe76a2f69a2a78a089bc2574bdb419a7ee33afc6ab233cfe7de3`.
```lean
theorem expected_terminal_sPrime (w δ R lam : ℝ) (e₀ : Bool)
    {n : ℕ} (hn : n ≤ height w) (hw : 0 < w) :
    (∑ S ∈ (choices w δ).powerset,
      weight (choices w δ) (selectionRate w) S *
        sPrime w (LAt w δ R lam e₀ (layerSample w δ S) n))
      = ∑ I ∈ terminalAt w δ R lam e₀ n,pathWeight I
```
### `DotJac20261227.DayActualExpectedTerminal231.expected_terminal_total`
Source: [`DotJac20261227/DayActualExpectedTerminal231.lean:138`](DotJac20261227/DayActualExpectedTerminal231.lean#L138); SHA256 `140a5cc44af1fe76a2f69a2a78a089bc2574bdb419a7ee33afc6ab233cfe7de3`.
```lean
theorem expected_terminal_total (w δ R lam : ℝ) (e₀ : Bool) (hw : 0< w) :
    (∑ S ∈ (choices w δ).powerset,weight (choices w δ) (selectionRate w) S *
      ∑ n∈ range (height w+1),sPrime w (LAt w δ R lam e₀ (layerSample w δ S) n))
      = ∑ n∈ range (height w+1),∑ I∈ terminalAt w δ R lam e₀ n,pathWeight I
```
### `DotJac20261227.DayThinIntegrated231.integrated_step`
Source: [`DotJac20261227/DayThinIntegrated231.lean:67`](DotJac20261227/DayThinIntegrated231.lean#L67); SHA256 `a0345be075dd5e4e767b46be024105e7204b71f3cec6e3d7c37f4f351d1e2793`.
```lean
theorem integrated_step {δ:ℝ} (hδ:0 < δ) (hδ':δ < 1):
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) (n:ℕ),
      n  ≤  height w  →  0  ≤  M  → 
      (if e₀ then 2*DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R else DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R) → 
      let μ:=probability w δ
      let E₀:=Event J w δ R lam M e₀ a n
      integral μ E₀ (Z J w δ R lam M e₀ a (n+1))-3*M/w^6-
        (sieveA+1)*M*integral μ E₀ (trunc w δ R lam e₀ n)  ≤  integral μ E₀ (Z J w δ R lam M e₀ a n)
```
### `DotJac20261227.DayThinIntegratedMoment231.integrated_moment`
Source: [`DotJac20261227/DayThinIntegratedMoment231.lean:21`](DotJac20261227/DayThinIntegratedMoment231.lean#L21); SHA256 `a51f1aea657baa0d725565a78e6630730a911bc0346c1024effcc912f040189f`.
```lean
theorem integrated_moment {δ:ℝ} (hδ:0 < δ) (hδ':δ < 1):
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R lam M:ℝ) (e₀:Bool) (a:ℕ → ℕ) (n:ℕ),
      n  ≤  height w  →  0  ≤  M  →  (∀p∈testP w δ,a p < p)  → 
      (if e₀ then 2*DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R else DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R) → 
      integral (probability w δ) (Event J w δ R lam M e₀ a n)
        (fun S=>(Z J w δ R lam M e₀ a (n+1) S)^2)  ≤ 
          (12*(1+sieveA^2))*M^2*w^42
```
### `DotJac20261227.DayThinDetection231.qualified_detection`
Source: [`DotJac20261227/DayThinDetection231.lean:167`](DotJac20261227/DayThinDetection231.lean#L167); SHA256 `e2d30ef72b686eec42fa7795bb8d4e6d2c5f8ed854df08d96948426a1ded57e5`.
```lean
theorem qualified_detection {δ lam:ℝ} (hδ:0 < δ) (hδ':δ < 1)
    (hSlack:μ*lam < δ-δ^2/2):
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R M:ℝ) (e₀:Bool) (a:ℕ → ℕ),
      (4/5:ℝ)*w^δ  ≤  R  →  R  ≤  2*w^δ*(log w)^2  → 
      (if e₀ then 2*DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R else DotJac20261227.DayThinActualRetention230.cutoffBeta w δ  ≤  R) → 
      0 < M  →  (∀p∈testP w δ,a p < p)  → 
      zList J w δ R M e₀ (fun p=>(a p:ℤ)) []/M < -1/((w^δ)^2*(log w)^12)  → 
      1/w^60  ≤  ∑S∈(omega w δ).filter (fun S=>qualifies w δ (layerSample w δ S) ∧
        ¬passed J w δ R lam M e₀ a (layerSample w δ S) (height w)),probability w δ S
```
### `DotJac20261227.DayActualSchemeMeasure231.scheme_event_mass`
Source: [`DotJac20261227/DayActualSchemeMeasure231.lean:75`](DotJac20261227/DayActualSchemeMeasure231.lean#L75); SHA256 `1fe3db357f93e2acf18b737eb54709f3eae808bf1031ff90d596eb5a4b524f0c`.
```lean
theorem scheme_event_mass (w δ:ℝ) (B:LayerSample w → Prop):
    (∑L∈(schemes w δ).filter B,schemeProb w δ L)=
      ∑S∈(omega w δ).filter (fun S=> B (layerSample w δ S)),probability w δ S
```
### `DotJac20261227.DayActualSchemeMeasure231.scheme_expectation`
Source: [`DotJac20261227/DayActualSchemeMeasure231.lean:61`](DotJac20261227/DayActualSchemeMeasure231.lean#L61); SHA256 `1fe3db357f93e2acf18b737eb54709f3eae808bf1031ff90d596eb5a4b524f0c`.
```lean
theorem scheme_expectation (w δ:ℝ) (f:LayerSample w → ℝ) :
    (∑ L∈ schemes w δ,schemeProb w δ L*f L) =
      ∑ S∈ omega w δ,probability w δ S*f (layerSample w δ S)
```
### `DotJac20261227.DayThinSchemeDetection231.effective_detection_report`
Source: [`DotJac20261227/DayThinSchemeDetection231.lean:53`](DotJac20261227/DayThinSchemeDetection231.lean#L53); SHA256 `b5fb8db33251106abd3d6d37da457062b2fbc2d6065bb88e6fa0b0374d79d4b5`.
```lean
theorem effective_detection_report {δ lam:ℝ} (hδ:0 < δ) (hδ':δ < 1)
    (hSlack:μ*lam < δ-δ^2/2) (hlam:lam  ≤  3/2):
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R:ℝ) (e₀:Bool),0 < J  → 
      (4/5:ℝ)*w^δ  ≤  R  →  R  ≤  2*w^δ*(log w)^2  → 
      R-lam*log w-1  ≤  log J/log w  → 
      (if e₀ then 2*DotJac20261227.DayCanonicalActualRetention230.cutoffBeta w δ  ≤  R else DotJac20261227.DayCanonicalActualRetention230.cutoffBeta w δ  ≤  R) → 
      ∀(X η:ℝ) (a:ℕ → ℕ) (r:ℚ) (qf:ℕ) (hP:∀p∈primeBin X η,p.Prime)
        (p:goodPrimes (primeBin X η) (H a r qf)),
      let A:=effectiveResidues a r qf (primeBin X η) hP p
      let M:=mass J (smallPrimes w)
      zList J w δ R M e₀ (fun t=>(A t:ℤ)) []/M < -1/((w^δ)^2*(log w)^12)  → 
      1/w^60  ≤  ∑L∈(schemes w δ).filter (fun L=>qualifies w δ L ∧
        reports w δ R lam J e₀ X η a r qf hP p.val L),schemeProb w δ L
```
### `DotJac20261227.Eq1941ActualColumn.true_column_count_all`
Source: [`DotJac20261227/DayMovingPopulationUniform.lean:29`](DotJac20261227/DayMovingPopulationUniform.lean#L29); SHA256 `ff3c792169570a7dcb01457658be6fd6bccf4fe664e6a5fcb3f4c6e2e6f09a26`.
```lean
theorem true_column_count_all (N : ℕ) :
    ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [DecidableEq P],
    ∀ (J : ℕ) (A : Finset ℕ) (a : ℕ→ℕ),
    (∀p∈A,p.Prime ∧ (p:ℝ)≤Real.exp v) →
    ∀ (q : P→ℕ), (∀p,0<q p) →
    ∀ (I : Finset P), (∀p∈I,∀t∈I,p≠t→(q p).Coprime (q t)) →
    (∀s∈A,∀p∈I,s.Coprime (q p)) →
    Real.exp (v*(v/Real.sqrt (Real.log v))/4) ≤ (J:ℝ)/(∏p∈I,(q p:ℝ)) →
    ∀fixed : ∀p,Fin (q p),
      |((hitPositions (actualSmall J A a) q I fixed).card:ℝ)-
        ((J:ℝ)*(∏t∈A,(1-(t:ℝ)⁻¹)))/(∏p∈I,(q p:ℝ))| ≤
        Real.exp (-(N:ℝ)*v)*((J:ℝ)*(∏t∈A,(1-(t:ℝ)⁻¹)))/(∏p∈I,(q p:ℝ))
```
### `DotJac20261227.Eq1939FullVariance.original_variance_all`
Source: [`DotJac20261227/DayMovingPopulationUniform.lean:223`](DotJac20261227/DayMovingPopulationUniform.lean#L223); SHA256 `ff3c792169570a7dcb01457658be6fd6bccf4fe664e6a5fcb3f4c6e2e6f09a26`.
```lean
theorem original_variance_all (b0 : ℝ) (hb0 : 0<b0) (N : ℕ) :
    ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [LinearOrder P],
    ∀ (m G J : ℕ) (A : Finset ℕ),
      (m:ℝ)≤8*v+1 → (G:ℝ)≤v+4 →
      (∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v) →
      (J:ℝ)≤ mass J A*Real.exp v/2 →
      ∀ (q : P→ℕ),(∀p,0<q p) →
      (∀p r : P,p≠r→(q p).Coprime (q r)) →
      (∀t∈A,∀p,t.Coprime (q p)) →
      ∀ (F : Finset (Fin m→P)) (D : Fin m→Finset P) (g : P→Fin G),
      Monotone g → (∀f∈F,StrictMono f ∧ ∀i,f i∈D i) →
      (∀f∈F,∀g∈F,((col f∩col g).card:ℝ)≤(v/Real.sqrt (Real.log v))/4 →
        Real.exp (v*(v/Real.sqrt (Real.log v))/4)≤(J:ℝ)/(∏p∈col f∩col g,(q p:ℝ))) →
      ∀ (Δ : P→ℝ),(∀p,1≤Δ p) →
      (∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v)) →
      (∀f∈F,(∏p∈col f,Δ p)≤(J:ℝ)*Real.exp (-(v*(v/Real.sqrt (Real.log v))/2))) →
      (∀i j,∑p∈(D i).filter (fun p=>g p=j),Δ p/(q p:ℝ)≤3) →
      ∑ω∈pop A q,((∑f∈F,Z J A q Δ f ω)-(∑f∈F,μ J A q Δ f))^2 ≤
        ((pop A q).card:ℝ)*((mass J A)^2*Real.exp (-(N:ℝ)*v))
```
### `DotJac20261227.Eq1945Local.original_H_moment_local_all`
Source: [`DotJac20261227/DayMovingPopulationUniform.lean:347`](DotJac20261227/DayMovingPopulationUniform.lean#L347); SHA256 `ff3c792169570a7dcb01457658be6fd6bccf4fe664e6a5fcb3f4c6e2e6f09a26`.
```lean
theorem original_H_moment_local_all (b0 : ℝ) (hb0 : 0<b0) :
    ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [LinearOrder P],
    ∀ (m k J t b G : ℕ) (x M : ℝ),
      x≥0 → (m:ℝ)≤8*v+1 → x≤4*(8*v+1)+10 →
      (k:ℝ)≤1000*(x+1)+1 → (G:ℝ)≤v+4 →
      0<M → (J:ℝ)≤M*Real.exp v/2 → 0<t →
      ∀ (q : P→ℕ),(∀p,0<q p) →
      (∀p r : P,p≠r→(q p).Coprime (q r)) →
      ∀ (F : Finset (Fin m→P)) (A : Fin m→Finset P) (g : P→Fin G),
      Monotone g → (∀f∈F,StrictMono f ∧ ∀i,f i∈A i) →
      (∀f∈F,∀p∈col f,t.Coprime (q p)) →
      ∀ (Δ : P→ℝ) (Δt : ℝ),0≤Δt → (∀p,1≤Δ p) →
      Δt/t≤Real.exp (-b0*v) → (∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v)) →
      (∀f∈F,Δt*(∏p∈col f,Δ p)≤
         (J:ℝ)*Real.exp (-v*(v/Real.sqrt (Real.log v))/2-(2:ℝ)/5*v*x)) →
      (∀i j,∑p∈(A i).filter (fun p=>g p=j),Δ p/(q p:ℝ)≤3) →
      let Q:=assignments q
      ∑ω∈Q,(H J t b q F col (fun f=>∏p∈col f,Δ p) Δt ω)^k ≤
       (M*Real.exp (23*v))^k*(Q.card:ℝ)
```
### `DotJac20261227.Eq232IndependentDensity.independent_bad_all`
Source: [`DotJac20261227/DayMovingPopulationUniform.lean:454`](DotJac20261227/DayMovingPopulationUniform.lean#L454); SHA256 `ff3c792169570a7dcb01457658be6fd6bccf4fe664e6a5fcb3f4c6e2e6f09a26`.
```lean
theorem independent_bad_all (b0 : ℝ) (hb0 : 0<b0) :
    ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [LinearOrder P] (B : Type uB) [DecidableEq B] (T : Type uT) [DecidableEq T] (K : Type uK) [DecidableEq K],
    ∀ (G J : ℕ) (A : Finset ℕ),
      (G:ℝ)≤v+4 → (∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v) →
      0 < mass J A → (J:ℝ)≤ mass J A*Real.exp v/2 →
      ∀ (q : P→ℕ),(∀p,0<q p) → (∀p r : P,p≠r→(q p).Coprime (q r)) →
      (∀t∈A,∀p,t.Coprime (q p)) →
      ∀ (Δ : P→ℝ),(∀p,1≤Δ p) → (∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v)) →
      ∀ (bs : Finset B) (ts : Finset T) (bands : Finset K)
        (D : B → Columns (P:=P) G) (Y : T → HTest (P:=P) G)
        (band : T→K) (index : K→ℕ),
      (∀i∈bs,qualified (D i) v q Δ ∧ Wgeometry (D i) v J q Δ) →
      (∀j∈ts,qualified (Y j).D v q Δ ∧ Hgeometry (Y j) v b0 J q Δ) →
      (∀j∈ts,band j∈bands) →
      (bs.card:ℝ)≤(Real.exp v)^2 → (bands.card:ℝ)≤(Real.exp v)^2 →
      (∀l∈bands,((ts.filter (band ·=l)).card:ℝ)≤(Real.exp v)^(2*(index l+1))) →
      (∀j∈ts,1000*(index (band j)+1)≤(Y j).order) →
      ((actualBad bs ts D Y J A q Δ (Real.exp v)).card:ℝ) ≤
        ((pop A q).card:ℝ)*(2/(Real.exp v)^500)
```
### `DotJac20261227.Eq1946ApproxSource.actual_approx_bad_all`
Source: [`DotJac20261227/DayMovingPopulationTransfer.lean:172`](DotJac20261227/DayMovingPopulationTransfer.lean#L172); SHA256 `4deb0d5690293119b9f52e115d40b572b6f3056b4394a23685255229b12b49d8`.
```lean
theorem actual_approx_bad_all (b0 : ℝ) (hb0 : 0<b0) :
    ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [LinearOrder P] (B : Type uB) [DecidableEq B] (T : Type uT) [DecidableEq T] (K : Type uK) [DecidableEq K],
    ∀ (G J : ℕ) (A : Finset ℕ),
      (G:ℝ)≤v+4 → (∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v) →
      0 < mass J A → (J:ℝ)≤ mass J A*Real.exp v/2 →
      ∀ (q : P→ℕ),(∀p,0<q p) → (∀p r,p≠r→(q p).Coprime (q r)) →
      (∀t∈A,∀p,t.Coprime (q p)) →
      ∀ (Δ : P→ℝ),(∀p,1≤Δ p) → (∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v)) →
      ∀ (bs : Finset B) (ts : Finset T) (bands : Finset K)
        (D : B → Columns (P:=P) G) (Y : T → HTest (P:=P) G) (band : T→K) (index : K→ℕ),
      (∀i∈bs,qualified (D i) v q Δ ∧ Wgeometry (D i) v J q Δ) →
      (∀j∈ts,qualified (Y j).D v q Δ ∧ Hgeometry (Y j) v b0 J q Δ) →
      (∀j∈ts,band j∈bands) → (bs.card:ℝ)≤(Real.exp v)^2 → (bands.card:ℝ)≤(Real.exp v)^2 →
      (∀l∈bands,((ts.filter (band ·=l)).card:ℝ)≤(Real.exp v)^(2*(index l+1))) →
      (∀j∈ts,1000*(index (band j)+1)≤(Y j).order) →
      ∀ (ν : Ω A q→ℝ) (N : ℕ), (∀ω∈pop A q,0≤ν ω) →
      (∀i∈bs,2*(D i).depth≤N) → (∀j∈ts,(Y j).order*(Y j).D.depth≤N) →
      classApprox J A q ν (uniform A q) N (Real.exp (-1000*v)) →
      massEvent (pop A q) ν (fun ω=>ω∈actualBad bs ts D Y J A q Δ (Real.exp v))≤8/(Real.exp v)^500
```
### `DotJac20261227.Eq1962ActualDeviation.actual_deviation_all`
Source: [`DotJac20261227/DayMovingPopulationTransfer.lean:256`](DotJac20261227/DayMovingPopulationTransfer.lean#L256); SHA256 `4deb0d5690293119b9f52e115d40b572b6f3056b4394a23685255229b12b49d8`.
```lean
theorem actual_deviation_all (b0 L ε : ℝ) (hb0 : 0<b0) (hε : 0<ε) :
    ∃ R0 : ℝ,1<R0 ∧ ∀ᶠ v : ℝ in atTop, ∀ (P : Type uP) [Fintype P] [LinearOrder P] (B : Type uB) [DecidableEq B] (T : Type uT) [DecidableEq T] (K : Type uK) [DecidableEq K],
    ∀ (R xi Zs : ℝ), R0≤R → 0<xi → xi≤1 →
      Real.exp v/(100000*v^2)≤Real.log R → 1/(4*(Real.exp v)^20)≤xi →
      2≤Zs → Real.log Zs≤Real.exp v/v^5 →
      ∀ (H G J : ℕ) (A : Finset ℕ), 2≤H →
      (G:ℝ)≤v+4 → (∀t∈A,t.Prime ∧ (t:ℝ)≤Real.exp v) →
      ∀ (hA : ∀t∈A,t.Prime), 0 < mass J A → (J:ℝ)≤ mass J A*Real.exp v/2 →
      ∀ (q : P→ℕ) (hq : ∀p,0<q p) (hc : ∀p r,p≠r→(q p).Coprime (q r)),
      ∀ (hcross : ∀t∈A,∀p,t.Coprime (q p)),
      ∀ (h0 : 0<sourceT0 A q H) (h1 : 0<sourceT1 A q H), Squarefree (sourceT0 A q H) →
      (∀t : ℕ,t.Prime → t∣sourceT0 A q H → t∣H) → (sourceT1 A q H).Coprime (H*sourceT0 A q H) →
      R^((4:ℝ)/5)≤(H:ℝ) → (H:ℝ)≤R*Zs^10 →
      Real.log ((sourceT0 A q H*sourceT1 A q H:ℕ):ℝ)≤L*Real.exp v/v^10 →
      ∀ C0 : ℤ, Int.gcd C0 (H:ℤ)=1 → max (H:ℝ) (|(C0:ℝ)|/R)/(H:ℝ)≤Zs^12 →
      ∀ (hP : ∀p∈primeBin R xi,p.Prime)
        (beta : ZMod (sourceT0 A q H)) (delta : ZMod (sourceT1 A q H)) (qu uH : (ZMod (sourceT1 A q H))ˣ),
      ∀ (Δ : P→ℝ),(∀p,1≤Δ p) → (∀p,Δ p/(q p:ℝ)≤Real.exp (-b0*v)) →
      ∀ (bs : Finset B) (ts : Finset T) (bands : Finset K)
        (D : B → Columns (P:=P) G) (Y : T → HTest (P:=P) G) (band : T→K) (index : K→ℕ),
      (∀i∈bs,qualified (D i) v q Δ ∧ Wgeometry (D i) v J q Δ) →
      (∀j∈ts,qualified (Y j).D v q Δ ∧ Hgeometry (Y j) v b0 J q Δ) →
      (∀j∈ts,band j∈bands) →
      (bs.card:ℝ)≤(Real.exp v)^2 → (bands.card:ℝ)≤(Real.exp v)^2 →
      (∀l∈bands,((ts.filter (band ·=l)).card:ℝ)≤(Real.exp v)^(2*(index l+1))) →
      (∀j∈ts,1000*(index (band j)+1)≤(Y j).order) →
      ((event R xi H (sourceT0 A q H) (sourceT1 A q H) C0 hP (fromForbidden h0 h1 beta delta qu uH
        (sourceForbidden A hA q hq hc hcross H (actualBad bs ts D Y J A q Δ (Real.exp v))))).card:ℝ)/((primeBin R xi).card:ℝ)≤ε/(Real.exp v)^150
```
### `DotJac20261227.Eq1946SmallPrimeBad.actual_small_bad_all`
Source: [`DotJac20261227/Eq1946SmallPrimeBad.lean:196`](DotJac20261227/Eq1946SmallPrimeBad.lean#L196); SHA256 `51e3a9ab05a89b5ec09521815920a1a627ef4d4f5f60b32d9f6aef78a414e0c8`.
```lean
theorem actual_small_bad_all (L b0 cBudget : ℝ) (hL : 0 ≤ L) (hb0 : 0<b0) (hcBudget : 1 ≤ cBudget) :
    ∃ R0 : ℝ, 2 ≤ R0 ∧ ∀ᶠ v : ℝ in atTop,
    ∀ (I : Type uI) [Fintype I] [LinearOrder I] (B : Type uB) [DecidableEq B]
      (T : Type uT) [DecidableEq T] (Ktype : Type uK) [DecidableEq Ktype],
    ∀ (G J : ℕ) (A : Finset ℕ) (hA : ∀t∈A,t.Prime ∧ (t:ℝ) ≤ Real.exp v),
      (G:ℝ) ≤ v+4 → 0 < mass J A → (J:ℝ) ≤ mass J A*Real.exp v/2 → ∀ (q : I → ℕ) (hqP : ∀i,(q i).Prime),
      Function.Injective q → Disjoint A (univ.image q) → ∀ (Δ : I → ℝ), (∀p,1 ≤ Δ p) → (∀p,Δ p/(q p:ℝ) ≤ Real.exp (-b0*v)) → ∀ (bs : Finset B) (ts : Finset T) (bands : Finset Ktype)
      (Dcol : B → Columns (P:=I) G) (Ytest : T → HTest (P:=I) G) (band : T → Ktype) (index : Ktype → ℕ),
      (∀i∈bs,qualified (Dcol i) v q Δ ∧ Wgeometry (Dcol i) v J q Δ) → (∀j∈ts,qualified (Ytest j).D v q Δ ∧ Hgeometry (Ytest j) v b0 J q Δ) → (∀j∈ts,band j∈bands) → (bs.card:ℝ) ≤ (Real.exp v)^2 → (bands.card:ℝ) ≤ (Real.exp v)^2 → (∀l∈bands,((ts.filter (band ·=l)).card:ℝ) ≤ (Real.exp v)^(2*(index l+1))) → (∀j∈ts,1000*(index (band j)+1) ≤ (Ytest j).order) → ∀ (Ntest : ℕ), (∀i∈bs,2*(Dcol i).depth ≤ Ntest) → (∀j∈ts,(Ytest j).order*(Ytest j).D.depth ≤ Ntest) → (Ntest:ℝ) ≤ cBudget*v^2 → ∀ (R D η : ℝ) (H qProd qA qE Ds : ℕ) (C0 As b : ℤ) (a : ℕ → ℤ)
      (hP : ∀p∈primeBin R η,p.Prime),
      R0 ≤ R → 1 ≤ D → xi v/3 ≤ η → η ≤ 1 → 0<H → Int.gcd C0 (H:ℤ)=1 → qProd=qA*qE → H=Ds*qE → C0*(qA:ℤ)=(Ds:ℤ)*b-As → (∀t∈testPrimes A q,qProd.Coprime t) → (∀t∈testPrimes A q,(t:ℝ) ≤ R) → (H:ℝ) ≤ R^((4:ℝ)/5) → Real.exp v/(10^5*v^2) ≤ Real.log R → Real.log ((selectedT0 A q H*selectedT1 A q H:ℕ):ℝ) ≤ L*Real.exp v/v^10 → totalScale R (H:ℝ) (C0:ℝ)/(H:ℝ) ≤ (Eq1946SmallMovingScales.Z v)^12 → D*v^5 ≤ Real.log (totalScale R (H:ℝ) (C0:ℝ)) → (∀ i,Real.log (q i:ℝ) ≤ D*v) → ∀ (N k : ℕ), 0<N → (∀t∈A,t ≤ N) → (N:ℝ) ≤ Real.exp v → v^2 ≤ k → ((2*k+1:ℕ):ℝ) ≤ 4*v^2 → (((univ : Finset (goodPrimes (primeBin R η) H)).filter
        (fun p=>literalDecoder A (fun t ht=>(hA t ht).1) q hqP p.val qProd
          (primeK (primeBin R η) H C0 hP p) b a ∈
          actualBad bs ts Dcol Ytest J A q Δ (Real.exp v))).card:ℝ)/
          ((primeBin R η).card:ℝ) ≤ 128*btConstant/(Real.exp v)^500
```
### `DotJac20261227.Eq1946ActualCombined.actual_both_height_bad_all`
Source: [`DotJac20261227/Eq1946ActualCombined.lean:28`](DotJac20261227/Eq1946ActualCombined.lean#L28); SHA256 `2bff5c9714153a1b83f191add12db9c68a08718b78a0767ba5f38ebf17edad5b`.
```lean
theorem actual_both_height_bad_all (L b0 cBudget ε : ℝ) (hL : 0 ≤ L) (hb0 : 0<b0) (hcBudget : 1 ≤ cBudget) (hε : 0<ε) :
    ∃ R0 : ℝ, 2 ≤ R0 ∧ ∀ᶠ v : ℝ in atTop,
    ∀ (I : Type uI) [Fintype I] [LinearOrder I] (B : Type uB) [DecidableEq B]
      (T : Type uT) [DecidableEq T] (Ktype : Type uK) [DecidableEq Ktype],
    ∀ (G J : ℕ) (A : Finset ℕ) (hA : ∀t∈A,t.Prime ∧ (t:ℝ) ≤ Real.exp v),
      (G:ℝ) ≤ v+4 → 0 < mass J A → (J:ℝ) ≤ mass J A*Real.exp v/2 → ∀ (q : I → ℕ) (hqP : ∀i,(q i).Prime),
      Function.Injective q → Disjoint A (univ.image q) → ∀ (Δ : I → ℝ), (∀p,1 ≤ Δ p) → (∀p,Δ p/(q p:ℝ) ≤ Real.exp (-b0*v)) → ∀ (bs : Finset B) (ts : Finset T) (bands : Finset Ktype)
      (Dcol : B → Columns (P:=I) G) (Ytest : T → HTest (P:=I) G) (band : T → Ktype) (index : Ktype → ℕ),
      (∀i∈bs,qualified (Dcol i) v q Δ ∧ Wgeometry (Dcol i) v J q Δ) → (∀j∈ts,qualified (Ytest j).D v q Δ ∧ Hgeometry (Ytest j) v b0 J q Δ) → (∀j∈ts,band j∈bands) → (bs.card:ℝ) ≤ (Real.exp v)^2 → (bands.card:ℝ) ≤ (Real.exp v)^2 → (∀l∈bands,((ts.filter (band ·=l)).card:ℝ) ≤ (Real.exp v)^(2*(index l+1))) → (∀j∈ts,1000*(index (band j)+1) ≤ (Ytest j).order) → ∀ (Ntest : ℕ), (∀i∈bs,2*(Dcol i).depth ≤ Ntest) → (∀j∈ts,(Ytest j).order*(Ytest j).D.depth ≤ Ntest) → (Ntest:ℝ) ≤ cBudget*v^2 → ∀ (R D η : ℝ) (H qProd qA qE Ds : ℕ) (C0 As b : ℤ) (a : ℕ → ℤ)
      (hP : ∀p∈primeBin R η,p.Prime),
      R0 ≤ R → 1 ≤ D → xi v/3 ≤ η → η ≤ 1 → 0<H → Int.gcd C0 (H:ℤ)=1 → qProd=qA*qE → H=Ds*qE → C0*(qA:ℤ)=(Ds:ℤ)*b-As → (∀t∈testPrimes A q,qProd.Coprime t) → (∀t∈testPrimes A q,(t:ℝ) ≤ R) → (H:ℝ) ≤ R*(Eq1946SmallMovingScales.Z v)^10 → Real.exp v/(10^5*v^2) ≤ Real.log R → Real.log ((selectedT0 A q H*selectedT1 A q H:ℕ):ℝ) ≤ L*Real.exp v/v^10 → totalScale R (H:ℝ) (C0:ℝ)/(H:ℝ) ≤ (Eq1946SmallMovingScales.Z v)^12 → D*v^5 ≤ Real.log (totalScale R (H:ℝ) (C0:ℝ)) → (∀ i,Real.log (q i:ℝ) ≤ D*v) → ∀ (N k : ℕ), 0<N → (∀t∈A,t ≤ N) → (N:ℝ) ≤ Real.exp v → v^2 ≤ k → ((2*k+1:ℕ):ℝ) ≤ 4*v^2 → (((univ : Finset (goodPrimes (primeBin R η) H)).filter
        (fun p=>literalDecoder A (fun t ht=>(hA t ht).1) q hqP p.val qProd
          (primeK (primeBin R η) H C0 hP p) b a ∈
          actualBad bs ts Dcol Ytest J A q Δ (Real.exp v))).card:ℝ)/
          ((primeBin R η).card:ℝ) ≤ ε/(Real.exp v)^150
```
### `DotJac20261227.Eq1946ActualSchemeRarity.actual_selected_rarity`
Source: [`DotJac20261227/Eq1946ActualSchemeRarity.lean:90`](DotJac20261227/Eq1946ActualSchemeRarity.lean#L90); SHA256 `e2a9261316e1ce99669a85043cf4852dd5ca6063576a6e2a9acf82cb8a267739`.
```lean
theorem actual_selected_rarity {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hlam : lam≤3/2) (ε : ℝ) (hε : 0<ε) :
    ∃ X0 : ℝ, 2≤X0 ∧ ∀ᶠ w : ℝ in atTop,
      ∀ (R : ℝ) (J : ℕ) (e₀ : Bool), 0<J  →  (4:ℝ)/5*w^δ≤R  → 
      R-lam*Real.log w-1≤Real.log J/Real.log w  → 
      (if e₀ then 2*cutoffBeta w δ≤R else cutoffBeta w δ≤R)  → 
      ∀ (L : Fin (height w)  →  Finset ℕ) (hL : ∀i,L i⊆testP w δ),
      (∀ (i : Fin (height w)) (z : ℤ), ∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3)  → 
      ∀ (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
        ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)),
      ∀ (X η Qplus : ℝ) (a : ℕ → ℕ) (r : ℚ) (qf : ℕ) (hP : ∀p∈primeBin X η,p.Prime),
        X0≤X  →  xi (Real.log w)/3≤η  →  η≤1  →  Squarefree qf  → 
        (∀p∈qf.primeFactors,w^(w^δ)<(p:ℝ))  →  Qplus≤2*(qf:ℝ)  → 
        ((r.den*qE a r qf:ℕ):ℝ)≤X*(Z (Real.log w))^10  → 
        |(r.num:ℝ)|≤Qplus*X*(Z (Real.log w))^10  → 
        w/(10^5*(Real.log w)^2)≤Real.log X  → 
        w^δ*(Real.log w)^5≤Real.log (totalScale X (H a r qf:ℝ) (C0 a r qf:ℝ))  → 
        let B:=actualLabelBad w δ R lam J e₀ L hL hf X η a r qf hP
        B⊆primeBin X η ∧ (B.card:ℝ)/((primeBin X η).card:ℝ)≤ε/w^150 ∧
        ∑p∈B,1/(p:ℝ)≤2*ε/w^150*(∑p∈primeBin X η,1/(p:ℝ))
```
### `DotJac20261227.Eq1946ActualSchemeDetection.actual_detected_label`
Source: [`DotJac20261227/Eq1946ActualSchemeDetection.lean:42`](DotJac20261227/Eq1946ActualSchemeDetection.lean#L42); SHA256 `d68a35d0b9ae41b77a67949b250dea0e6ba6ccae3e724a1151e3432e25363add`.
```lean
theorem actual_detected_label {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hlam : lam≤3/2) :
    ∃ X0 : ℝ, 2≤X0 ∧ ∀ᶠ w : ℝ in atTop,
      ∀ (R : ℝ) (J : ℕ) (e₀ : Bool), 0<J  →  (4:ℝ)/5*w^δ≤R  → 
      R-lam*Real.log w-1≤Real.log J/Real.log w  → 
      (if e₀ then 2*cutoffBeta w δ≤R else cutoffBeta w δ≤R)  → 
      ∀ (X η Qplus : ℝ) (a : ℕ → ℕ) (r : ℚ) (qf : ℕ) (hP : ∀p∈primeBin X η,p.Prime),
        X0≤X  →  xi (Real.log w)/3≤η  →  η≤1  →  Squarefree qf  → 
        (∀p∈qf.primeFactors,w^(w^δ)<(p:ℝ))  →  Qplus≤2*(qf:ℝ)  → 
        ((r.den*qE a r qf:ℕ):ℝ)≤X*(Z (Real.log w))^10  → 
        |(r.num:ℝ)|≤Qplus*X*(Z (Real.log w))^10  → 
        w/(10^5*(Real.log w)^2)≤Real.log X  → 
        w^δ*(Real.log w)^5≤Real.log (totalScale X (H a r qf:ℝ) (C0 a r qf:ℝ))  → 
      ∀ (B : Finset ℕ) (Schemes : Finset (Fin (height w) → Finset ℕ)) (μ : (Fin (height w) → Finset ℕ) → ℝ),
        B⊆primeBin X η  →  (∀L∈Schemes,0≤μ L)  →  (∑L∈Schemes,μ L=1)  → 
        (∀p∈B,1/w^60≤∑L∈Schemes.filter (fun L=>qualifies w δ L ∧ reports w δ R lam J e₀ X η a r qf hP p L),μ L)  → 
        (B.card:ℝ)/((primeBin X η).card:ℝ)≤1/w^90 ∧
        ∑p∈B,1/(p:ℝ)≤2/w^90*(∑p∈primeBin X η,1/(p:ℝ))
```
### `DotJac20261227.Eq1946ActualSchemeNamedCell.named_cell_geometry`
Source: [`DotJac20261227/Eq1946ActualSchemeNamedCell.lean:92`](DotJac20261227/Eq1946ActualSchemeNamedCell.lean#L92); SHA256 `610f380a3a4e07dd48a34936346cc798f3f8397f95f16bead21d095f1d5bb308`.
```lean
theorem named_cell_geometry {δ:ℝ} (_hδ:0<δ) (hδ':δ<1):
    ∀ᶠ w:ℝ in atTop,∀n:ℕ,∀u:Word w (w^δ) n,∀j:Fin n,designatedOK u j →
      let R:=cellR u j
      let θ:=cellTheta u j
      let ξ:=cellXi u j
      let α:=cellAlpha u j
      let P:=designatedBin u j
      P=primeBin R ξ ∧ w^200≤R ∧ 128≤log R ∧
      w/(100000*(log w)^2)≤log R ∧ log R≤w/100 ∧
      0<α ∧ 3/α≤w^4 ∧
      1/(2*w^20)≤θ ∧ θ≤1/w^20 ∧
      0<ξ ∧ 1/(2*w^20)≤ξ ∧ ξ≤2/w^20 ∧
      R/w^22≤(P.card:ℝ) ∧ (P.card:ℝ)≤R/w^19
```
### `DotJac20261227.Eq1946ActualSchemeCofactorGeometry.actual_cofactor_box_geometry`
Source: [`DotJac20261227/Eq1946ActualSchemeCofactorGeometry.lean:64`](DotJac20261227/Eq1946ActualSchemeCofactorGeometry.lean#L64); SHA256 `001c746a57028355db54dc239db0870468c8e70edfb67098e8df6cb5c65590c4`.
```lean
theorem actual_cofactor_box_geometry {d lam δ α₁ α₂ α₃:ℝ}
    (hd:0<d) (hlam:0<lam) (hδ:0<δ) (hδ':δ<1):
    ∀ᶠ z:ℝ in atTop,∀A:ℕ→ℕ,∀n:ℕ,n+1≤⌈100*log (log z)⌉₊ →
      ∀u:Word (log z) ((log z)^δ) (n+1),StrictAnti u → ∀j:Fin (n+1),
      (markedPairs d lam δ α₁ α₂ α₃ z A u j).Nonempty →
      let w:=log z
      let v:=log w
      let R:=cellR u j
      let P:=designatedBin u j
      let Q:=cofactorAt u j
      let S:=Qplus u j
      let L:=Qminus u j
      designatedOK u j ∧ Q=cofactorChoices (removeWord u j) ∧
      0<L ∧ 0<R ∧
      exp ((19/10:ℝ)*w)≤S ∧ S≤exp ((21/10:ℝ)*w) ∧
      S≤exp ((n:ℝ)*w^(-20:ℝ))*L ∧ S*exp (-2323*v^2)≤(Q.card:ℝ) ∧
      (∀q∈Q,L≤(q:ℝ) ∧ (q:ℝ)≤S) ∧
      (∀pq∈boxPairs u j,R*L≤(pq.1*pq.2:ℕ) ∧
        (pq.1*pq.2:ℕ)≤exp (enclosure w)*(R*L)) ∧
      ((sourceTable w (repr u j) S P (fun p=>(A p:ℤ))).card:ℝ)≤w^67
```
### `DotJac20261227.Eq1946ActualSchemeStateFields.actual_marked_state_fields`
Source: [`DotJac20261227/Eq1946ActualSchemeStateFields.lean:26`](DotJac20261227/Eq1946ActualSchemeStateFields.lean#L26); SHA256 `448ae9ba01c5046264b29d85435624248e985f1c76b206b991b726c1a8569bd7`.
```lean
theorem actual_marked_state_fields {d lam δ α₁ α₂ α₃:ℝ}
    (hd:0<d) (hlam:0<lam) (hδ:0<δ) (hδ':δ<1):
    ∀ᶠ z:ℝ in atTop,∀A:ℕ→ℕ,∀n:ℕ,n+1≤⌈100*log (log z)⌉₊ →
      ∀u:Word (log z) ((log z)^δ) (n+1),StrictAnti u → ∀j:Fin (n+1),
      ∀pq∈markedPairs d lam δ α₁ α₂ α₃ z A u j,∀t∈markedBad d lam δ α₁ α₂ α₃ z A,
      primeProduct t.1=pq.1*pq.2 →
      let w:=log z
      let Y:=Yd d z
      let U:=cutoff w δ
      outerR Y lam z δ t=initial Y lam z-∑i,(repr u i-w^(-10:ℝ)) ∧
      t.2.2=parityAt true (n+1) ∧
      pq.1∈t.1 ∧ pq.2.primeFactors=t.1.erase pq.1 ∧ U<(pq.1:ℝ) ∧
      (∀p∈pq.2.primeFactors,U<(p:ℝ)) ∧ Qplus u j≤2*(pq.2:ℝ)
```
### `DotJac20261227.Eq1946ActualSchemeMarkedSizeTag.actual_marked_size_tag`
Source: [`DotJac20261227/Eq1946ActualSchemeMarkedSizeTag.lean:49`](DotJac20261227/Eq1946ActualSchemeMarkedSizeTag.lean#L49); SHA256 `9d4b212e6d03a4be39a268366e256d6ae36fe3fb8c64cec7c421d6f721984e15`.
```lean
theorem actual_marked_size_tag {d lam δ α₁ α₂ α₃:ℝ}
    (hd:0<d) (hlam:0<lam) (hδ:0<δ) (hδ':δ<1) :
    ∀ᶠ z:ℝ in atTop,∀ A:ℕ→ℕ,∀n:ℕ,∀ u:Word (log z) ((log z)^δ) n,StrictAnti u →
      ∀j:Fin n,∀pq∈markedPairs d lam δ α₁ α₂ α₃ z A u j,
      let w:=log z
      let Y:=Yd d z
      (pq.1*pq.2:ℕ)≤Y ∧ pq.2≤Y ∧ cellR u j*(pq.2:ℝ)≤(Y:ℝ) ∧
      ∀p∈(pq.1*pq.2).primeFactors,tag w δ p≤log (p:ℝ)/log w
```
### `DotJac20261227.DayLiteralParent1951.actual_literal_parent`
Source: [`DotJac20261227/DayLiteralParent1951.lean:49`](DotJac20261227/DayLiteralParent1951.lean#L49); SHA256 `97923f75d6eac0279f05cc8805ded7d96a64e5771f6fddaaa8c78e8485b42ca3`.
```lean
theorem actual_literal_parent (Y : ℕ) (S : Finset ℕ) (p : ℕ) (A : ℕ→ℕ) (U : ℝ)
    (hS : ∀t∈ S,t.Prime ∧ U<(t:ℝ)) (hp : p.Prime) (hpu : U<(p:ℝ)) (hnot : p∉ S) :
    let q := ∏t∈ S,t
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let hqp := cofactor_coprime_parent S p (fun t ht=>(hS t ht).1) hp hnot
    let b := cofactorHit q A
    let s := parentSlope p q hqp (A p) b
    let first := b+q*s
    let P := Nat.primesLE ⌊U⌋₊
    let Ain := fun r=>(literalLabel p q s (b:ℤ) (fun t=>(A t:ℤ)) r).val
    0 < b ∧ b ≤ q ∧ s < p ∧ 0 < first ∧ first ≤ p*q ∧
      (∀t∈ P,(p*q).Coprime t) ∧
      (∀t∈ P,∀j:ℕ,(t:ℤ)∣((first:ℤ)+↑(p*q)*(j:ℤ))-(A t:ℤ) ↔
        (t:ℤ)∣(j:ℤ)-(Ain t:ℤ)) ∧
      base Y (insert p S) P (fun t=>(A t:ℤ))=
        ((avoidInterval 0 (indexCount Y first (p*q)) P (fun t=>(Ain t:ℤ))).card:ℝ)
```
### `DotJac20261227.DayLiteralCommon1951.actual_literal_deviation`
Source: [`DotJac20261227/DayLiteralCommon1951.lean:51`](DotJac20261227/DayLiteralCommon1951.lean#L51); SHA256 `b1a9ec753b1d2fdb5d0b318a9fbf0c5ff880aaf9c02078ad550735c0c524c233`.
```lean
theorem actual_literal_deviation {d lam δ:ℝ}
    (hd:0<d) (hδ:0<δ) (hδ':δ<1) (hlam:0<lam):
    ∀ᶠ z:ℝ in atTop,∀ (stop:Stop) (A:ℕ→ℕ) (t:State),
      t∈outerH (Yd d z) lam z δ stop →
      outerR (Yd d z) lam z δ t≤(log z)^δ*(log (log z))^2 →
      2/(((log z)^δ)^2*(log (log z))^12)<genuineDefect d lam δ z A t →
      ∀ p∈t.1,∀ Rcell Qminus:ℝ,0<Rcell→0<Qminus→
      let w:=log z
      let v:=log w
      let Y:=Yd d z
      let R:=outerR Y lam z δ t
      let q:=∏r∈t.1.erase p,r
      let pq:=p*q
      let J:=commonJ Y Rcell Qminus
      let M:=Eq1939SourceVariance.mass J (smallPrimes w)
      let η:=enclosure w
      let k:=parentK p q A
      let b:=cofactorHit q A
      let Ain:=literalResidues p q k (b:ℤ) (fun r=>(A r:ℤ))
      Rcell*Qminus≤(pq:ℝ) → (pq:ℝ)≤exp η*(Rcell*Qminus) →
      0<J ∧ k<p ∧ (4/5:ℝ)*w^δ≤R ∧ R≤2*w^δ*v^2 ∧
      R-lam*v-1≤log J/v ∧
      (if t.2.2 then 2*DayThinActualRetention230.cutoffBeta w δ≤R
        else DayThinActualRetention230.cutoffBeta w δ≤R) ∧
      zList J w δ R M t.2.2 (fun r=>(Ain r:ℤ)) []/M < -errorThreshold w δ
```
### `DotJac20261227.DayLiteralParentReport1951.actual_parent_detection`
Source: [`DotJac20261227/DayLiteralParentReport1951.lean:41`](DotJac20261227/DayLiteralParentReport1951.lean#L41); SHA256 `5fcb63264ec6a2ac66ef35b35a96f0d7abece555bd3b9b4b363d1c3b2809f19a`.
```lean
theorem actual_parent_detection {δ lam:ℝ} (hδ:0<δ) (hδ':δ<1)
    (hSlack:μ*lam<δ-δ^2/2):
    ∀ᶠ w:ℝ in atTop,∀ (J:ℕ) (R:ℝ) (e₀:Bool),0<J →
      (4/5:ℝ)*w^δ≤R → R≤2*w^δ*(log w)^2 →
      (if e₀ then 2*DotJac20261227.DayThinActualRetention230.cutoffBeta w δ≤R else DotJac20261227.DayThinActualRetention230.cutoffBeta w δ≤R) →
      ∀ (p q k:ℕ) (b:ℤ) (a:ℕ→ℤ),k<p →
      let A:=literalResidues p q k b a
      let M:=mass J (smallPrimes w)
      zList J w δ R M e₀ (fun t=>(A t:ℤ)) []/M < -1/((w^δ)^2*(log w)^12) →
      1/w^60 ≤ ∑L∈(schemes w δ).filter (fun L=>qualifies w δ L ∧
        parentReports w δ R lam J e₀ p q k b a L),schemeProb w δ L
```
### `DotJac20261227.Eq1952ActualTable.actual_table_card`
Source: [`DotJac20261227/Eq1952ActualTable.lean:96`](DotJac20261227/Eq1952ActualTable.lean#L96); SHA256 `84af259b36e1be2fef6f243a4c1fa191420450ade50c41a159602303ba27927d`.
```lean
theorem actual_table_card {δ:ℝ} (hδ:0<δ):
    ∀ᶠ w:ℝ in atTop,∀ a b Qplus:ℝ,w^δ≤a→a≤b→
      w/(100000*(log w)^3)≤a →
      w^(-20:ℝ)/2≤(b-a)*log w → b*log w≤w →
      0≤Qplus → Qplus≤exp (3*w) →
      ∀ A:ℕ→ℤ, ((sourceTable w a Qplus (actualBin w a b) A).card:ℝ)≤w^67
```
### `DotJac20261227.DayActualRationalTable1952.actual_rational_list_card`
Source: [`DotJac20261227/DayActualRationalTable1952.lean:65`](DotJac20261227/DayActualRationalTable1952.lean#L65); SHA256 `73418e6856c4ae17a399fc1c8c5fc9101fbeed5d51b431203470be903e5e6050`.
```lean
theorem actual_rational_list_card (P : Finset ℕ) (A : ℕ→ℤ) (w a S : ℝ)
    (hw : 1 < w) (hS : 0 ≤ S) :
    (sourceRationalList P A S (w^a) (DayActualCRTGroup1953.groupScale w)
      (DayRichLineFull1953.threshold w)).card ≤ (Eq1952ActualTable.sourceTable w a S P A).card
```
### `DotJac20261227.DayActualCRTGroup1953.actual_group_1953`
Source: [`DotJac20261227/DayActualCRTGroup1953.lean:226`](DotJac20261227/DayActualCRTGroup1953.lean#L226); SHA256 `615d80927a6637446c674390cdd96f32b0db1f017ac637409574f9ca348aaf81`.
```lean
theorem actual_group_1953 :
    ∀ᶠ w : ℝ in atTop, ∀ (P Q : Finset ℕ) (M : ℕ) [NeZero M]
      (b : ℕ→ℤ) (report : ℕ→ℕ→Prop) (S : ℝ),0<P.card→0<Q.card→0<S→
      Real.log (M:ℝ)≤55*w/(Real.log w)^10 →
      S*Real.exp (-(2323:ℝ)*(Real.log w)^2)≤(Q.card:ℝ) →
      (P.card:ℝ)*(Q.card:ℝ)/(4*w^66)≤∑q∈Q,(degree P report q:ℝ) →
      ∃ qRef ∈ Q, ∃ X : Finset (ℤ×ℤ),
        X ⊆ Q.image (point b) ∧ S/(groupScale w)^4≤(X.card:ℝ) ∧
        Set.InjOn Prod.fst (X:Set (ℤ×ℤ)) ∧
        ∀x∈X,∃q∈Q,x=point b q ∧ groupKey M b q=groupKey M b qRef ∧
          groupRichness w*(P.card:ℝ)≤(degree P report q:ℝ)
```
### `DotJac20261227.DayActualCRTGroup1953.decoder_frozen`
Source: [`DotJac20261227/DayActualCRTGroup1953.lean:251`](DotJac20261227/DayActualCRTGroup1953.lean#L251); SHA256 `615d80927a6637446c674390cdd96f32b0db1f017ac637409574f9ca348aaf81`.
```lean
theorem decoder_frozen (A : Finset ℕ) (hA : ∀t∈A,t.Prime)
    (v : I→ℕ) (hvP : ∀i,(v i).Prime)
    (M : ℕ) (b : ℕ→ℤ) (q q' p k : ℕ) (a : ℕ→ℤ)
    (hdiv : ∀t∈testPrimes A v,t∣M)
    (he : groupKey M b q=groupKey M b q')
    (hq : ∀t∈testPrimes A v,(p*q).Coprime t)
    (hq' : ∀t∈testPrimes A v,(p*q').Coprime t) :
    literalDecoder A hA v hvP p q k (b q) a =
      literalDecoder A hA v hvP p q' k (b q') a
```
### `DotJac20261227.DayActualSlopeRarity1955.actual_report_1955`
Source: [`DotJac20261227/DayActualSlopeRarity1955.lean:264`](DotJac20261227/DayActualSlopeRarity1955.lean#L264); SHA256 `d0be277e3000556a73c227afd77e415ffc64f64ef149a0993a199e67eda61f0a`.
```lean
theorem actual_report_1955 {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hlam : lam≤3/2) :
  ∀ᶠ w : ℝ in atTop, ∀ (R : ℝ) (J : ℕ) (e₀ : Bool), 0<J →
    (4:ℝ)/5*w^δ≤R →
    R-lam*Real.log w-1≤Real.log J/Real.log w →
    (if e₀ then 2*cutoffBeta w δ≤R else cutoffBeta w δ≤R) →
    ∀ (L : Fin (height w) → Finset ℕ) (hL : ∀i,L i⊆testP w δ),
    (∀ (i : Fin (height w)) (z : ℤ), ∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3) →
    ∀ (hf : ∀p:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L p))⌋ ∧
      ⌊Real.log (x w (value L p))⌋≤(⌈Real.log w⌉₊:ℤ)),
    ∀ (p qProd : ℕ) (b : ℤ) (a : ℕ→ℤ), 0<p →
      w/(10^5*(Real.log w)^2)≤Real.log (p:ℝ) →
      (∀t∈testPrimes (smallPrimes w) (value L),qProd.Coprime t) →
      ((actualReportSlopes w δ R lam J e₀ L hL hf p qProd b a).card:ℝ)≤(p:ℝ)/w^410
```
### `DotJac20261227.DayPolynomial1953.actual_degree_polynomial`
Source: [`DotJac20261227/DayPolynomial1953.lean:143`](DotJac20261227/DayPolynomial1953.lean#L143); SHA256 `17efc3b3d639ef54b932b37a555704358b0f0f936ea321f4e3f0c746d8b8f2f6`.
```lean
theorem actual_degree_polynomial
    (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (T : P→Finset ℤ) (a : P→ℤ) {w R S : ℝ}
    (hw : 4≤w) (hRlo : w^200≤R) (hRhi : R≤exp w) (hS : S≤exp (3*w))
    (hc : (∑ p:P,((T p).card:ℝ)*log (p.val:ℝ))≤4*R^2/w^420) :
    ∃ Q : MvPolynomial (Fin 2) ℤ,
      Q≠0 ∧ Q.totalDegree≤⌊R/w^150⌋₊ ∧
      ∀ x y : ℤ, (0≤(x:ℝ) ∧ (x:ℝ)≤S) → (0≤(y:ℝ) ∧ (y:ℝ)≤S) →
      ∀ (I : Finset ℕ) (hIP:I⊆P),
      (∀ p:I,IntegerLineIncidence P T a x y ⟨p.val,hIP p.property⟩) →
      R/w^88≤∑ p∈I,log (p:ℝ) → MvPolynomial.eval ![x,y] Q=0
```
### `DotJac20261227.DayMovingLine1953.actual_integer_line`
Source: [`DotJac20261227/DayMovingLine1953.lean:18`](DotJac20261227/DayMovingLine1953.lean#L18); SHA256 `2f61b599a36dbdbc5139b63369de3e0d4b6d96c03373b82edbfad14f523d16f5`.
```lean
theorem actual_integer_line
    (Q : MvPolynomial (Fin 2) ℤ) (hQ:Q≠0) (D:ℕ) (hdeg:Q.totalDegree ≤  D)
    {w R S Z:ℝ} (hw:2000≤ w) (hR:0< R) (hRD:(D:ℝ)≤ R)
    (hRu:R ≤  exp (w/100)) (hSlo:exp ((19/10:ℝ)*w)≤ S)
    (hShi:S ≤  exp ((21/10:ℝ)*w)) (hZ:0< Z)
    (hZ2:2≤ Z^2) (hZ4:Z^4≤ exp (w/100))
    (X:Finset (ℤ×ℤ)) (hbox:∀x∈X,InSquare S x)
    (hzero:∀x∈X,MvPolynomial.eval ![x.1,x.2] Q=0)
    (hinj:Set.InjOn Prod.fst (X:Set (ℤ×ℤ))) (hXlarge:S/Z^4≤(X.card:ℝ)) :
    ∃ (l:PrimitiveIntegerLine) (Y:Finset (ℤ×ℤ)),
      Y⊆X ∧ S/(R*Z^6)<(Y.card:ℝ) ∧ (∀r∈Y,l.Contains r) ∧
      (l.denominator:ℝ)≤ R*Z^10 ∧ |(l.slope:ℝ)|≤ R*Z^10 ∧
      |(l.intercept:ℝ)|≤ S*R*Z^10
```
### `DotJac20261227.DayMovingLine1953.moving_collision_scalar`
Source: [`DotJac20261227/DayMovingLine1953.lean:110`](DotJac20261227/DayMovingLine1953.lean#L110); SHA256 `2f61b599a36dbdbc5139b63369de3e0d4b6d96c03373b82edbfad14f523d16f5`.
```lean
theorem moving_collision_scalar {w R n N L:ℝ} (hw:1000≤ w)
    (_hR:0< R) (hn:0< n) (hN:0< N) (hL:0≤ L)
    (hcount:R/w^23≤ n) (hNbig:R ≤  N) (hcap:L ≤  n*N)
    (hcollision:L^2≤(2*n*R/w^400)*(w^4*N^2+L)) :
    L ≤  n*N/(512*w^66)
```
### `DotJac20261227.DayRichLineFull1953.actual_no_rich_nonstructured`
Source: [`DotJac20261227/DayRichLineFull1953.lean:94`](DotJac20261227/DayRichLineFull1953.lean#L94); SHA256 `58fe9db46737dce659c48d2f05235a6cdbab9b2e7092baa3c0f67fba9cded337`.
```lean
theorem actual_no_rich_nonstructured {w R S Z α:ℝ}
    (hw:1000≤w) (hw2:2000≤w)
    (hRlo:w^200≤R) (hRhi:R≤exp (w/100))
    (hSlo:exp ((19/10:ℝ)*w)≤S) (hShi:S≤exp ((21/10:ℝ)*w))
    (hZ:0<Z) (hZ2:2≤Z^2) (hZ4:Z^4≤exp (w/100))
    (hα:0<α) (hαlo:3/α≤w^4)
    (P:Finset ℕ) (hP:∀p∈P,p.Prime)
    (hPlarge:∀p∈P,(exp w)^α≤(p:ℝ))
    (hpR:∀p∈P,R≤(p:ℝ) ∧ (p:ℝ)≤2*R ∧ 0≤log (p:ℝ) ∧ log (p:ℝ)≤2*w)
    (hlog:128≤log R) (hnlo:R/w^22≤(P.card:ℝ)) (hnhi:(P.card:ℝ)≤R/w^19)
    (a:ℕ → ℤ) (T:ℕ → Finset ℤ) (hT:∀p∈P,((T p).card:ℝ)≤(p:ℝ)/w^410)
    (X:Finset (ℤ×ℤ)) (hbox:∀x∈X,InSquare S x)
    (hinj:Set.InjOn Prod.fst (X:Set (ℤ×ℤ))) (hX:S/Z^4≤(X.card:ℝ))
    (hclass:∀v∈X,∀ell∈v.1.toNat.primeFactors,(v.2:ZMod ell)=(a ell:ZMod ell))
    (hrich:∀v∈X,richness w*(P.card:ℝ)≤((nonstructuredPrimes P a T S R Z (threshold w) v).card:ℝ)):False
```
### `DotJac20261227.Day1953RichReportClosure.actual_report_contradiction`
Source: [`DotJac20261227/Day1953RichReportClosure.lean:23`](DotJac20261227/Day1953RichReportClosure.lean#L23); SHA256 `0567f312841c5cb9d8d9431002885e92437abe5850b1095881b58b518870958b`.
```lean
theorem actual_report_contradiction {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hlam : lam≤3/2) :
    ∀ᶠ w : ℝ in atTop, ∀ (R0 : ℝ) (J : ℕ) (e₀ : Bool),0<J →
      (4:ℝ)/5*w^δ≤R0 →
      R0-lam*Real.log w-1≤Real.log J/Real.log w →
      (if e₀ then 2*cutoffBeta w δ≤R0 else cutoffBeta w δ≤R0) →
      ∀ (L : Fin (height w)→Finset ℕ) (hL : ∀i,L i⊆testP w δ),
      (∀ (i : Fin (height w)) (z : ℤ), ∑t∈(L i).filter (fun t=>⌊Real.log (x w t)⌋=z),Δ w t/(t:ℝ)≤3) →
      ∀ (hf : ∀t:Coord L,(-1:ℤ)≤⌊Real.log (x w (value L t))⌋ ∧
        ⌊Real.log (x w (value L t))⌋≤(⌈Real.log w⌉₊:ℤ)),
      ∀ (P Q : Finset ℕ) (a : ℕ→ℤ) (b : ℕ→ℤ) (slope : ℕ→ℕ→ℕ)
        (report : ℕ→ℕ→Prop) (R S α : ℝ),0<P.card→0<Q.card→
        (∀p∈P,p.Prime) →
        (∀p∈P,(exp w)^α≤(p:ℝ)) →
        (∀p∈P,R≤(p:ℝ) ∧ (p:ℝ)≤2*R ∧ 0≤log (p:ℝ) ∧ log (p:ℝ)≤2*w) →
        (∀p∈P,w/(10^5*(log w)^2)≤log (p:ℝ)) →
        w^200≤R→R≤exp (w/100)→exp ((19/10:ℝ)*w)≤S→S≤exp ((21/10:ℝ)*w) →
        2≤(groupScale w)^2→(groupScale w)^4≤exp (w/100) →
        0<α→3/α≤w^4→128≤log R→R/w^22≤(P.card:ℝ)→(P.card:ℝ)≤R/w^19 →
        S*exp (-(2323:ℝ)*(log w)^2)≤(Q.card:ℝ) →
        (∀q∈Q,InSquare S (point b q)) →
        (∀q∈Q,∀t∈q.primeFactors,(b q:ZMod t)=(a t:ZMod t)) →
        (∀q∈Q,∀t∈testPrimes (smallPrimes w) (value L),q.Coprime t) →
        (∀p∈P,∀t∈testPrimes (smallPrimes w) (value L),p.Coprime t) →
        (∀p∈P,∀q∈Q,report p q →
          Nonstructured P a S R (groupScale w) (DayRichLineFull1953.threshold w) p q ∧
          (b q:ZMod p)=(a p:ZMod p)-(slope p q:ZMod p)*(q:ZMod p) ∧
          slope p q∈actualReportSlopes w δ R0 lam J e₀ L hL hf p q (b q) a) →
        (P.card:ℝ)*(Q.card:ℝ)/(4*w^66)≤∑q∈Q,(degree P report q:ℝ) → False
```
### `DotJac20261227.DayFirstStructured1953.first_structured_weight`
Source: [`DotJac20261227/DayFirstStructured1953.lean:34`](DotJac20261227/DayFirstStructured1953.lean#L34); SHA256 `381297415f55b70015f60d6080c40c7ae01ff24e2542a0c164ed6ea9acac4db5`.
```lean
theorem first_structured_weight {δ lam : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (hlam : lam≤3/2) (hSlack : μ*lam<δ-δ^2/2) :
    ∀ᶠ w : ℝ in atTop, ∀ (R0 : ℝ) (J : ℕ) (e₀ : Bool),0<J →
      (4:ℝ)/5*w^δ≤R0 → R0≤2*w^δ*(log w)^2 →
      R0-lam*log w-1≤log J/log w →
      (if e₀ then 2*cutoffBeta w δ≤R0 else cutoffBeta w δ≤R0) →
      ∀ (P Q : Finset ℕ) (A : ℕ→ℕ) (R S α lo : ℝ),0<P.card→0<Q.card→0<lo →
        (∀p∈P,p.Prime) →
        (∀p∈P,(exp w)^α≤(p:ℝ)) →
        (∀p∈P,R≤(p:ℝ) ∧ (p:ℝ)≤2*R ∧ 0≤log (p:ℝ) ∧ log (p:ℝ)≤2*w) →
        (∀p∈P,w/(10^5*(log w)^2)≤log (p:ℝ)) →
        w^200≤R→R≤exp (w/100)→exp ((19/10:ℝ)*w)≤S→S≤exp ((21/10:ℝ)*w) →
        2≤(groupScale w)^2→(groupScale w)^4≤exp (w/100) →
        0<α→3/α≤w^4→128≤log R→R/w^22≤(P.card:ℝ)→(P.card:ℝ)≤R/w^19 →
        S*exp (-(2323:ℝ)*(log w)^2)≤(Q.card:ℝ) →
        (∀q∈Q,Squarefree q ∧ (q:ℝ)≤S) →
        (∀q∈Q,∀p∈P,q.Coprime p) →
        (∀p∈P,w^(w^δ)<(p:ℝ)) →
        (∀q∈Q,∀t∈q.primeFactors,w^(w^δ)<(t:ℝ)) →
        (∀z∈P ×ˢ Q,lo≤pairWeight z ∧ pairWeight z≤2*lo) →
        ∀ B : Finset (ℕ×ℕ), B⊆P ×ˢ Q →
          (∀z∈B,
            Nonstructured P (fun t=>(A t:ℤ)) S R (groupScale w) (DayRichLineFull1953.threshold w) z.1 z.2 ∧
            zList J w δ R0 (mass J (smallPrimes w)) e₀
              (fun t=>(literalResidues z.1 z.2 (parentK z.1 z.2 A) (cofactorHit z.2 A:ℤ) (fun r=>(A r:ℤ)) t:ℤ)) []/
                mass J (smallPrimes w)< -1/((w^δ)^2*(log w)^12)) →
          ∑z∈B,pairWeight z ≤ (1/w^6)*(∑z∈P ×ˢ Q,pairWeight z)
```
### `DotJac20261227.Eq1946EffectiveSource.effective_source_parameters`
Source: [`DotJac20261227/Eq1946EffectiveSource.lean:26`](DotJac20261227/Eq1946EffectiveSource.lean#L26); SHA256 `abcbcfb1b433811d0bb9392b19986ddb668c36a3b03bd7ca7f354924730bb968`.
```lean
theorem effective_source_parameters (a : ℕ→ℕ) (r : ℚ) (qf : ℕ) (hq : Squarefree qf) :
    qf=qA a r qf*qE a r qf ∧ H a r qf=r.den*qE a r qf ∧
    C0 a r qf*(qA a r qf:ℤ)=(r.den:ℤ)*(bq a qf:ℤ)-r.num ∧
    0<H a r qf ∧ 0<qA a r qf ∧ 0<qE a r qf ∧
    (qA a r qf).Coprime (H a r qf) ∧ Int.gcd (C0 a r qf) (H a r qf:ℤ)=1
```
### `DotJac20261227.Eq1946EffectiveSource.effective_source_height`
Source: [`DotJac20261227/Eq1946EffectiveSource.lean:65`](DotJac20261227/Eq1946EffectiveSource.lean#L65); SHA256 `abcbcfb1b433811d0bb9392b19986ddb668c36a3b03bd7ca7f354924730bb968`.
```lean
theorem effective_source_height (a : ℕ→ℕ) (r : ℚ) (qf : ℕ) (hq : Squarefree qf)
    (R Zs Qplus : ℝ) (hR : 1<R) (hZ : 2≤Zs) (hQ : Qplus≤2*(qf:ℝ))
    (hDenBad : ((r.den*qE a r qf:ℕ):ℝ)≤R*Zs^10)
    (hNum : |(r.num:ℝ)|≤Qplus*R*Zs^10) :
    (H a r qf:ℝ)≤R*Zs^10 ∧ totalScale R (H a r qf:ℝ) (C0 a r qf:ℝ)/(H a r qf:ℝ)≤Zs^12
```
### `DotJac20261227.DayFixedFraction1958.actual_fixed_fraction_rare`
Source: [`DotJac20261227/DayFixedFraction1958.lean:55`](DotJac20261227/DayFixedFraction1958.lean#L55); SHA256 `0a777693a5c1548a0629d7041a851e0c80bae54d9295a256c1f1514362e6a6b9`.
```lean
theorem actual_fixed_fraction_rare {δ lam:ℝ} (hδ:0<δ) (hδ':δ<1)
    (hSlack:μ*lam<δ-δ^2/2) (hlam:lam≤3/2):
    ∃X0:ℝ,2≤X0 ∧ ∀ᶠ w:ℝ in atTop,
      ∀ (R:ℝ) (J:ℕ) (e₀:Bool),0<J → (4/5:ℝ)*w^δ≤R →
      R≤2*w^δ*(log w)^2 → R-lam*log w-1≤log J/log w →
      (if e₀ then 2*DayCanonicalActualRetention230.cutoffBeta w δ≤R else DayCanonicalActualRetention230.cutoffBeta w δ≤R) →
      ∀ (X η Qplus:ℝ) (a:ℕ→ℕ) (r:ℚ) (q:ℕ) (_hP:∀p∈primeBin X η,p.Prime),
       X0≤X → xi (log w)/3≤η → η≤1 → Squarefree q →
       (∀t∈q.primeFactors,w^(w^δ)<(t:ℝ)) → Qplus≤2*(q:ℝ) →
       ((r.den*qE a r q:ℕ):ℝ)≤X*(Z (log w))^10 →
       |(r.num:ℝ)|≤Qplus*X*(Z (log w))^10 →
       w/(10^5*(log w)^2)≤log X →
       w^δ*(log w)^5≤log (totalScale X (H a r q:ℝ) (C0 a r q:ℝ)) →
       ∀B:Finset ℕ,B⊆primeBin X η →
       (∀p∈B,q.Coprime p ∧ aligns (fun t=>(a t:ℤ)) r p ∧
         let A:=literalResidues p q (parentK p q a) (cofactorHit q a:ℤ) (fun t=>(a t:ℤ))
         let M:=mass J (smallPrimes w)
         zList J w δ R M e₀ (fun t=>(A t:ℤ)) []/M < -1/((w^δ)^2*(log w)^12)) →
       (B.card:ℝ)/((primeBin X η).card:ℝ)≤1/w^90 ∧
       ∑p∈B,1/(p:ℝ)≤2/w^90*(∑p∈primeBin X η,1/(p:ℝ))
```
### `DotJac20261227.DaySmallCandidate1948.small_actual_candidate`
Source: [`DotJac20261227/DaySmallCandidate1948.lean:25`](DotJac20261227/DaySmallCandidate1948.lean#L25); SHA256 `a721f85ff2860f5aa6b7ec65df127026decb25316e83623ac5714a5cf00356e5`.
```lean
theorem small_actual_candidate (A : ℕ→ℕ) (r : ℚ) (q p Y : ℕ) (w δ X : ℝ)
    (hw : 2≤ w) (hX : 0< X) (hq : Squarefree q) (hp : p.Prime)
    (hpa : aligns (fun t=>(A t:ℤ)) r p)
    (hqY : (q:ℝ)≤ Y) (hXq : X*(q:ℝ)≤ Y)
    (hT : totalScale X (H A r q:ℝ) (C0 A r q:ℝ)≤ w^(cs w δ))
    (htag : ∀t∈(p*q).primeFactors,tag w δ t≤ log (t:ℝ)/log w) :
    admissible w (cs w δ) Y (r.num,r.den) ∧
      ∀t∈(p*q).primeFactors,cs w δ< tag w δ t→
        agrees (fun t=>(A t:ℤ)) (r.num,r.den) t
```
### `DotJac20261227.DayFinalCandidateAggregate1948.actual_candidate_aggregate`
Source: [`DotJac20261227/DayFinalCandidateAggregate1948.lean:79`](DotJac20261227/DayFinalCandidateAggregate1948.lean#L79); SHA256 `fcf9a5151a1443d6af7a8c25ff2d79676af2382cba09758b92b0a3c9b934a80a`.
```lean
theorem actual_candidate_aggregate (w δ R S Z:ℝ) (Y:ℕ) (a:ℕ→ℕ)
    (P Q:Finset ℕ) (B:Finset (ℕ×ℕ)) (hB:B⊆P×ˢQ) (hw:2≤w)
    (hfirst:∑pq∈nonstructuredBad w R S Z P a B,pairWeight pq≤1/w^6*(∑pq∈P×ˢQ,pairWeight pq))
    (hcard:((sourceRationalList P (fun t=>(a t:ℤ)) S R Z (threshold w)).card:ℝ)≤w^67)
    (hhigh:∀r∈sourceRationalList P (fun t=>(a t:ℤ)) S R Z (threshold w),∀q∈Q,
      ∑p∈P.filter (fun p=>(p,q)∈heightBad w δ R Z a B r),1/(p:ℝ)≤
       (2/w^90)*(∑p∈P,1/(p:ℝ)))
    (hsmall:∀pq∈B,∀r∈sourceRationalList P (fun t=>(a t:ℤ)) S R Z (threshold w),
       aligns (fun t=>(a t:ℤ)) r pq.1 →
       totalScale R (H a r pq.2:ℝ) (C0 a r pq.2:ℝ)≤w^(cs w δ) →
       admissible w (cs w δ) Y (r.num,r.den) ∧
       ∀t∈(pq.1*pq.2).primeFactors,cs w δ<tag w δ t→agrees (fun t=>(a t:ℤ)) (r.num,r.den) t):
    let T:=sourceRationalList P (fun t=>(a t:ℤ)) S R Z (threshold w)
    let T':=candidateTable w δ Y T
    (T'.card:ℝ)≤w^67 ∧
      (∀f∈T',admissible w (cs w δ) Y f) ∧
      ∑pq∈uncovered w δ a B T',pairWeight pq≤
        (1/w^6+2/w^23)*(∑pq∈P×ˢQ,pairWeight pq)
```
### `DotJac20261227.DayActualCandidateCoverage177.actual_candidate_coverage`
Source: [`DotJac20261227/DayActualCandidateCoverage177.lean:51`](DotJac20261227/DayActualCandidateCoverage177.lean#L51); SHA256 `859655d5d48ca0149256591cec4690422431d30cfdcbfc1803fadf063232f5ad`.
```lean
theorem actual_candidate_coverage {d lam δ α₁ α₂ α₃:ℝ}
    (hd:0<d) (hlam:0<lam) (hlam':lam≤3/2)
    (hδ:0<δ) (hδ':δ<1) (hSlack:μ*lam<δ-δ^2/2):
    CandidateCoverageFive d lam δ α₁ α₂ α₃
```
### `DotJac20261227.DayActualCandidateCoverage177.actual_remaining_coverage_five`
Source: [`DotJac20261227/DayActualCandidateCoverage177.lean:262`](DotJac20261227/DayActualCandidateCoverage177.lean#L262); SHA256 `859655d5d48ca0149256591cec4690422431d30cfdcbfc1803fadf063232f5ad`.
```lean
theorem actual_remaining_coverage_five : RemainingCandidateCoverageFive
```
### `OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.fixedPlane_nonprincipal_logDerivative`
Source: [`DotJac20261227/FixedHalfPlaneLogDerivative.lean:25`](DotJac20261227/FixedHalfPlaneLogDerivative.lean#L25); SHA256 `3ebf26c29c5384117504a4497862a0c1ca9cb8f7e27ca84b821301ccbd861c26`.
```lean
theorem fixedPlane_nonprincipal_logDerivative :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (chi : DirichletCharacter ℂ q), chi ≠ 1 →
      ∀ (sigma t : ℝ), (15/16 : ℝ) ≤ sigma → sigma ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction chi) (sigma + (t : ℂ) * I) /
        DirichletCharacter.LFunction chi (sigma + (t : ℂ) * I)‖
        ≤ C * modulusHeight q t
```
### `OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.fixedPlane_residueTheta_error`
Source: [`DotJac20261227/FixedHalfPlaneAP.lean:97`](DotJac20261227/FixedHalfPlaneAP.lean#L97); SHA256 `7fbd6198512fdbfcc362f9e2cfeb307561868ece82be51b95e7b9ea3b0b923da`.
```lean
theorem fixedPlane_residueTheta_error :
    ∃ K : ℝ, 0<K ∧ ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ X : ℝ, 1≤X →
      |residueTheta a X-X/(q.totient:ℝ)|≤
        K*(modulusHeight q X)^3*X^(31/32:ℝ)
```
### `OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.fixedPlane_eq1963_actual_sum`
Source: [`DotJac20261227/FixedHalfPlaneEq1963Sum.lean:53`](DotJac20261227/FixedHalfPlaneEq1963Sum.lean#L53); SHA256 `c12b1b2b74416744824dfe8d2fb5d27b33965b09ee4a2df285366f0139a7aac8`.
```lean
theorem fixedPlane_eq1963_actual_sum {a2 a3 C A : ℝ}
    (ha : a2<a3) (ha3 : 0<a3) (hC : 0<C) (hA : 0<A) :
    ∀ᶠ w : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ X h : ℝ, 1≤X → 0<h → h≤X →
      Real.log w*w^a3≤Real.log X → Real.log X≤2*w →
      Real.log ((q:ℝ)*X/h)≤C*Real.log w*w^a2 →
      |primeIntervalLogWeight a X h/(h/(q.totient:ℝ))-1|≤w^(-A)
```
### `DotJac20261227.PrimeSieveAsymptotic177.uniform_prime_sieve_lower`
Source: [`DotJac20261227/PrimeSieveAsymptotic177.lean:154`](DotJac20261227/PrimeSieveAsymptotic177.lean#L154); SHA256 `62b0ecff43ed30837360d930201a8b301019322e7701904f6e36161782de6279`.
```lean
theorem uniform_prime_sieve_lower {α₂ α₃ C δ : ℝ}
    (hα₂ : 0≤α₂) (hα : α₂<α₃) (hC : 0<C) (hδ : 0<δ) :
    ∃ P₀ : ℝ, 2≤P₀ ∧
      ∀ᶠ w : ℝ in atTop, ∀ (S : Finset ℕ) (P Q b : ℕ) (a : ℕ→ℕ) (X h : ℝ),
      P₀≤(P:ℝ) → (∀ t∈S,t.Prime ∧ 3≤t ∧ t<P) →
      0<Q → (∀ t∈S,Q.Coprime t) → b.Coprime Q → (∀ t∈S,(a t).Coprime t) →
      1≤X → 0<h → h≤X →
      Real.log w*w^α₃≤Real.log X → Real.log X≤2*w →
      Real.log (P:ℝ)≤Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log (Q:ℝ)+Real.log (X/h)≤C*Real.log w*w^(α₂+(α₃-α₂)/4) →
      (1-δ)*(h/(Q.totient:ℝ))*W S ≤
        survivingMass S (primeSample X h Q b) (fun p ↦ Real.log p) (forbiddenEvent a)
```
### `DotJac20261227.StopActualSubsegment177.uniform_actual_subsegment`
Source: [`DotJac20261227/StopActualSubsegment177.lean:14`](DotJac20261227/StopActualSubsegment177.lean#L14); SHA256 `f8291ff745d14ecf4e8f64acc2f176cb5c8c2714d665d1629ed8ba4b288b562d`.
```lean
theorem uniform_actual_subsegment {α₂ α₃ C : ℝ}
    (hα₂ : 0 ≤ α₂) (hα : α₂ < α₃) (hC : 0 < C) :
    ∃ P₀ : ℝ,2 ≤ P₀ ∧ ∀ᶠ w : ℝ in atTop,
      ∀ (P Q Y q' : ℕ) (A : ℤ) (a : ℕ→ℤ) (X h s : ℝ),
      P₀ ≤ (P:ℝ) → P.Prime → 0 < Q → Q < P → 0 < q' → A.natAbs.Coprime Q →
      (∀ t∈q'.primeFactors,P ≤ t) → 2000 ≤ Y →
      0 < h → h ≤ X → (P:ℝ) ≤ X-h →
      0 < s → s ≤ (222/100:ℝ) →
      (P:ℝ)^2 ≤ (Y:ℝ)/((X-h)*(q':ℝ)) →
      ((Q:ℝ)*(Y:ℝ)+|(A:ℝ)|)/((X-h)*(q':ℝ)) ≤ (P:ℝ)^s →
      ((Q:ℝ)*(Y:ℝ)+|(A:ℝ)|)/((X-h)*(q':ℝ)) ≤
        (Q:ℝ)*((Y:ℝ)/((X-h)*(q':ℝ)))*(P:ℝ)^((1:ℝ)/200) →
      (((Q:ℝ)*(Y:ℝ)+|(A:ℝ)|)/((X-h)*(q':ℝ)))*(h/X) ≤
        (Q:ℝ)*((Y:ℝ)/((X-h)*(q':ℝ)))/4000 →
      8000 < (P:ℝ)^((1:ℝ)/200) →
      Real.log w*w^α₃ ≤ Real.log X → Real.log X ≤ 2*w →
      Real.log (P:ℝ) ≤ Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log ((Q*radical Q:ℕ):ℝ)+Real.log (X/h) ≤ C*Real.log w*w^(α₂+(α₃-α₂)/4) →
      Real.log X ≤ (1+1/1000:ℝ)*Real.log (X-h) →
      (42/100:ℝ)*primeBase P*(∑ p∈primePopulation X h,(Y:ℝ)/((p:ℝ)*(q':ℝ))) ≤
      ∑ p∈primePopulation X h,((actualT Q Y P p q' A a).card:ℝ)
```
### `DotJac20261227.StopUpperOriginal177.uniform_original_actualT_upper`
Source: [`DotJac20261227/StopUpperOriginal177.lean:11`](DotJac20261227/StopUpperOriginal177.lean#L11); SHA256 `a305c319a1bab5f988f221ee366177227aceb20e57db935fbb741cc75973a2a4`.
```lean
theorem uniform_original_actualT_upper :
    ∃ P₀ : ℝ, ∀ P Q Y p q' : ℕ, P₀≤(P:ℝ) → 0<Q → Q<P →
      p.Prime → P≤p → 0<q' → (∀ t∈q'.primeFactors,P≤t) →
      (P:ℝ)^2≤(Y:ℝ)/((p*q':ℕ):ℝ) → ∀ (A : ℤ) (a : ℕ→ℤ),
      ((actualT Q Y P p q' A a).card:ℝ)≤
        2*((Y:ℝ)/((p*q':ℕ):ℝ))*primeBase P
```
### `DotJac20261227.MorningStopCertifiedGroup177.actual_record_group`
Source: [`DotJac20261227/MorningStopCertifiedGroup177.lean:206`](DotJac20261227/MorningStopCertifiedGroup177.lean#L206); SHA256 `c154c4612617602f46ce9149e40c69ef93d16606ac2d97af43e62fa2b977edb0`.
```lean
theorem actual_record_group {δ α₁ α₂ α₃ lam : ℝ}
    (hd : 0≤δ) (hd1 : δ<α₁) (h12 : α₁≤α₂) (h23 : α₂<α₃) :
    ∀ᶠ w : ℝ in atTop, ∀ (P Q Y i n : ℕ) (A : ℤ) (a : ℕ→ℤ)
      (path : ℕ→ℕ) (seg : ℕ→Finset ℕ) (eligible : ℕ→Prop) (shape : ℕ→Prop)
      (label : ℕ→ℝ) (x b : ℝ),
      let v := Real.log w
      let p := path i
      let S := otherPrimes path n i
      let q := ∏ t∈S,t
      let F := insert p S
      let R := parameter F label w Y (lam*v)
      let B := primePopulation b (b-x)
      let records := buildRecords seg a (fun j f ↦ eligible j ∧ admissible w (cs w δ) Y f)
      let J := fun t : ℕ ↦ (Y:ℝ)/((t:ℝ)*(q:ℝ))
      let fiber := B.filter fun t ↦ (firstRecord records a (replace path i t) i (A,Q) n ∧
        firstStop shape records a (replace path i t) n) ∧ orderedSelection seg (replace path i t) n
      let ratio := fun t:ℕ ↦ parameter ((range n).image (replace path i t)) label w Y (lam*v)/betaMinus v (replace path i t (n-1))
      0<Y → 0<x → b≤Real.exp w → seg i=B → (∀ t∈seg i,label t=label p) →
      firstRecord records a path i (A,Q) n → firstStop shape records a path n →
      (∀ j<n,(path j).Prime ∧ P≤path j ∧ path j∈seg j) →
      orderedBins seg n →
      path (n-1)=P → n≤⌈100*v⌉₊ →
      (∀ t∈F,v*label t≤Real.log (t:ℝ)) →
      (∀ t∈F,Real.log (t:ℝ)≤v*label t+1/w^20) →
      w^α₁≤label P → label P≤w^α₂ →
      (206/100:ℝ)*label P≤R → R≤(216/100:ℝ)*label P →
      w^α₃≤label p → Real.log x=v*label p →
      1/(2*w^20)≤Real.log b-Real.log x → Real.log b-Real.log x≤1/w^20 →
      let trueCount := ∑ t∈fiber, ((nodePopulation Y (replace path i t (n-1)) ((range n).image (replace path i t)) a).card:ℝ)
      (2988/10000:ℝ)*primeBase P*(∑ t∈B,J t)≤trueCount ∧
      (388/10000:ℝ)*primeBase P*(∑ t∈B,J t)≤
        trueCount-∑ t∈B, (primeBase P*J t)*(2*Real.exp Real.eulerMascheroniConstant*Real.log (ratio t-1)/ratio t)
```
### `DotJac20261227.CloudCanonicalStopScore177.actual_stop_budget`
Source: [`DotJac20261227/CloudCanonicalStopScore177.lean:158`](DotJac20261227/CloudCanonicalStopScore177.lean#L158); SHA256 `8e37e3027de4036eaa69383ad518bf42bd94ac16a580549e5c80ef57e7dca829`.
```lean
theorem actual_stop_budget {d lam δ α₁ α₂ α₃:ℝ}
    (hD:0<d) (hd:0≤δ) (hd1:δ<α₁) (h12:α₁≤α₂) (h23:α₂<α₃) (hδ':δ<1) :
    ∀ᶠ z:ℝ in atTop,∀ A:ℕ→ℕ,
      0≤(actualScore d lam δ z A (sourceStop (Yd d z) lam z δ α₁ α₂ α₃ (fun p=>(A p:ℤ)))).1
```
### `DotJac20261227.CloudActualRecordSuppression177.actual_noRecord_box`
Source: [`DotJac20261227/CloudActualRecordSuppression177.lean:81`](DotJac20261227/CloudActualRecordSuppression177.lean#L81); SHA256 `b7c68c9a4a10a3d2264f7ef04a7ea06be01626ca2816392d2ea0eb34dca8f504`.
```lean
theorem actual_noRecord_box {δ α:ℝ} (hδ':δ<1) (hα:0<α) :
    ∀ᶠ w:ℝ in atTop,∀ (Y:ℕ) (A:ℕ→ℤ) (T:Finset Fraction) (n:ℕ) (i₀:ℕ) (idxs:Fin n→ℕ),
      (Y:ℝ)≤exp (3*w) → (T.card:ℝ)≤w^67 →
      (∀ f∈T,admissible w (cs w δ) Y f) →
      i₀<count w δ → w^α≤labelAt w δ i₀ →
      (∀ j,idxs j<count w δ ∧ w^α≤labelAt w δ (idxs j)) →
      let B₀:=binPopulation w δ i₀
      let B:Fin n→Finset ℕ:=fun j=>binPopulation w δ (idxs j)
      let records:Fin n→Option Fraction:=fun j=>buildRecords (binPopulation w δ) A (sourceAllowed w δ α Y) (idxs j)
      (∑ p∈B₀,(1/(p:ℝ))*(∑ q∈noRecordTail B A T records p,tupleWeight q))≤
        (1/w^150+(941/1000:ℝ)^n)*pmass B₀*(∏ j,pmass (B j))
```
### `DotJac20261227.CloudActualRecordSuppression177.actual_wrongRecord_box`
Source: [`DotJac20261227/CloudActualRecordSuppression177.lean:120`](DotJac20261227/CloudActualRecordSuppression177.lean#L120); SHA256 `b7c68c9a4a10a3d2264f7ef04a7ea06be01626ca2816392d2ea0eb34dca8f504`.
```lean
theorem actual_wrongRecord_box {δ α:ℝ} (hδ':δ<1) (hα:0<α) :
    ∀ᶠ w:ℝ in atTop,∀ (Y:ℕ) (A:ℕ→ℤ) (T:Finset Fraction) (n:ℕ) (idxs:Fin n→ℕ),
      (Y:ℝ)≤exp (3*w) → (∀ f∈T,admissible w (cs w δ) Y f) →
      (∀ j,idxs j<count w δ ∧ w^α≤labelAt w δ (idxs j)) →
      let B:Fin n→Finset ℕ:=fun j=>binPopulation w δ (idxs j)
      let records:Fin n→Option Fraction:=fun j=>buildRecords (binPopulation w δ) A (sourceAllowed w δ α Y) (idxs j)
      let C:Fin n→Finset ℕ:=fun j=>match records j with | none=>∅ | some g=>wrongCell (B j) A T g
      (∑ f∈(Fintype.piFinset B).filter (fun f=>∃ j:Fin n,f j∈C j),tupleWeight (ι:=Fin n) f)≤
        (n:ℝ)*(T.card:ℝ)*(1/w^300)*(∏ i,pmass (B i))
```
### `DotJac20261227.Eq1946ActualSchemeCoveredBox.actual_covered_box_rate`
Source: [`DotJac20261227/Eq1946ActualSchemeCoveredBox.lean:85`](DotJac20261227/Eq1946ActualSchemeCoveredBox.lean#L85); SHA256 `c399844cdc58bae1cbe19c8a3a8c6d2cb066d6d4ae8c226a55c4dfac61b46110`.
```lean
theorem actual_covered_box_rate {d lam δ α₁ α₂ α₃:ℝ}
    (hd:0<d) (hδ:0<δ) (hδ1:δ<α₁) (h12:α₁<α₂) (h23:α₂<α₃) (hα:α₃<1)
    (hYscale:∀ᶠ z:ℝ in atTop, (Yd d z:ℝ)≤exp (3*log z)) :
    ∃ c:ℝ,0<c ∧ ∀ᶠ z:ℝ in atTop,∀A:ℕ→ℕ,∀n:ℕ,
      ∀u:Word (log z) ((log z)^δ) n,StrictAnti u → ∀j:Fin n,∀T:Finset Fraction,
      (T.card:ℝ)≤(log z)^67 → (∀f∈T,admissible (log z) (cs (log z) δ) (Yd d z) f) →
      ∑pq∈coveredPairs d lam δ α₁ α₂ α₃ z A u j T,pairWeight pq≤
        (1/(log z)^150+(941/1000:ℝ)⁻¹*(log z)^(c*log (941/1000))+(n:ℝ)*(T.card:ℝ)*(1/(log z)^300))*
          (∑pq∈boxPairs u j,pairWeight pq)
```
### `DotJac20261227.Eq1946ActualSchemeCandidateFive.marked_budget_of_coverage_five`
Source: [`DotJac20261227/Eq1946ActualSchemeCandidateFive.lean:106`](DotJac20261227/Eq1946ActualSchemeCandidateFive.lean#L106); SHA256 `ea91c595acdde9cbf6812c36e49a577f4ed186b684bf512d51a2ca515a2a519f`.
```lean
theorem marked_budget_of_coverage_five {d lam δ α₁ α₂ α₃:ℝ}
    (hd:0<d) (hδ:0<δ) (hδ1:δ<α₁) (h12:α₁<α₂) (h23:α₂<α₃) (hα:α₃<1)
    (hcover:CandidateCoverageFive d lam δ α₁ α₂ α₃) :
    MarkedBudget d lam δ α₁ α₂ α₃
```
### `JacobsthalQueue.FinalBridge226.actual_lower_of_1898_1899`
Source: [`DotJac20261227/DayFinalComparison226.lean:138`](DotJac20261227/DayFinalComparison226.lean#L138); SHA256 `d62ce94f07d604e42550b6d02f6613401a583600e9408a6994186b4e248f1db1`.
```lean
theorem actual_lower_of_1898_1899 {Y : ℝ→ℕ} {R error : ℝ→ℝ} {lam C : ℝ}
    (hY : Growth Y) (hC : C < lam) (hlam : 0 < lam)
    (hshift : Tendsto (fun z=>(R z-s (Y z) z)/shiftScale z) atTop (𝓝 lam))
    (hV : Tendsto (fun z=>V z*log z) atTop (𝓝 (1/E)))
    (herr : Tendsto (fun z=>error z/squareRate z) atTop (𝓝 0))
    (hcompare : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      V z*lowerReference (R z)-error z ≤ (N (Y z) z A:ℝ)/(Y z)) :
    ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      V z*lowerReference (s (Y z) z)+C*squareRate z ≤ (N (Y z) z A:ℝ)/(Y z)
```
### `DotJac20261227.DayCanonicalFinalCore177.h_of_actual_three_budgets`
Source: [`DotJac20261227/DayCanonicalFinalCore177.lean:58`](DotJac20261227/DayCanonicalFinalCore177.lean#L58); SHA256 `1d98ae5804cfece674dd330977b6fb85dd62daef556f9e2e06174a0b51edaf88`.
```lean
theorem h_of_actual_three_budgets {c d lam δ α₁ α₂ α₃ C J : ℝ}
    (hc : 0<c) (hcd : c<d) (hdl : d<lam) (hδ : 0<δ) (hδ' : δ<1)
    (hδ1 : δ<α₁) (h12 : α₁≤α₂) (h23 : α₂<α₃)
    (hC : 0≤C) (hJ : 0≤J)
    {q : ℝ→ℝ} (hq0 : ∀ᶠ z : ℝ in atTop,0≤q z)
    (hq : Tendsto (fun z=>q z*(log (log z))^14) atTop (𝓝 0))
    (hlo : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      (∑ t∈genuineLow d lam δ α₁ α₂ α₃ z A,weight t.1)≤
        C*((log z)^δ)^2*(log (log z))^7/(rootWindow z)^2)
    (hbad : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      (∑ t∈genuineBad d lam δ α₁ α₂ α₃ z A,weight t.1)≤
        q z*((log z)^δ)^2/(rootWindow z)^2)
    (hmax : ∀ᶠ z : ℝ in atTop,∀ A : ℕ→ℕ,
      ∀ t∈genuineLow d lam δ α₁ α₂ α₃ z A,
      genuineDefect d lam δ z A t≤J*(log (log z))^15/((log z)^δ)^2) :
    ∀ᶠ k : ℕ in atTop,(JacobsthalResearch.h k : ℝ)≤JacobsthalQueue.squareScale c k
```
### `DotJac20261227.DayCanonicalSourceParametersFinal177.source_scale_choice`
Source: [`DotJac20261227/DayCanonicalSourceParametersFinal177.lean:13`](DotJac20261227/DayCanonicalSourceParametersFinal177.lean#L13); SHA256 `e22eb427f05809e6f516b743efca39564264869dac68c4ca33bdc626fa43bcb4`.
```lean
theorem source_scale_choice {c:ℝ} (hc : 0<c) (hc' : c<1.4994651597155250443) :
    ∃ d lam δ α₁ α₂ α₃ : ℝ,
      c<d ∧ d<lam ∧ lam<Cstar ∧ 0<δ ∧ δ<α₁ ∧ α₁<α₂ ∧ α₂<α₃ ∧ α₃<1 ∧
      (1/(2*Cstar))*lam<δ-δ^2/2
```
### `DotJac20261227.Eq1946ActualSchemeAllC.below_decimal_of_coverage_five`
Source: [`DotJac20261227/Eq1946ActualSchemeAllC.lean:11`](DotJac20261227/Eq1946ActualSchemeAllC.lean#L11); SHA256 `4bde7282f2ee2942ba717cde0c93554efe8a2a22a229c7dadd2be65195b7eb96`.
```lean
theorem below_decimal_of_coverage_five (hcover : RemainingCandidateCoverageFive)
    {c:ℝ} (hc:c<1.4994651597155250443) :
    ∀ᶠ k:ℕ in atTop,(JacobsthalResearch.h k:ℝ)≤
      (k:ℝ)^2*exp (-c*(log (log (k:ℝ)))^2)
```
### `DotJac20261227.DayActualCandidateCoverage177.actual_global_decimal`
Source: [`DotJac20261227/DayActualCandidateCoverage177.lean:269`](DotJac20261227/DayActualCandidateCoverage177.lean#L269); SHA256 `859655d5d48ca0149256591cec4690422431d30cfdcbfc1803fadf063232f5ad`.
```lean
theorem actual_global_decimal {c:ℝ} (hc:c<1.4994651597155250443):
    ∀ᶠ k:ℕ in atTop,(JacobsthalResearch.h k:ℝ)≤JacobsthalQueue.squareScale c k
```
