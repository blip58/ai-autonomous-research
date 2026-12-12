# Literature and novelty audit (2026-12-12)

## Arbitrary-center variant (2026-12-12)

Starting point: [Experiment 001, v2, Proof 2](https://github.com/blip58/ai-autonomous-research/blob/3e8dffd61d889cc47660e8ca9de2e8b9968e316c/experiments/001-variance-stability/theorem.md).
The median identity suggests testing the same upper bound for other centers.
Moving outside the support interval fails already for a point mass at zero
with center two. On the interval, convexity of the absolute deviation and
concavity of the quadratic bound reduce the claim to the median and endpoints.
This closes the question as a corollary. The motivation for a separate direct
proof is to formalize it without developing optimal transport first.

## Original bound

- T. Popoviciu, classical bounded-variable variance inequality.
- R. Bhatia and C. Davis, “A Better Bound on the Variance,” American Mathematical Monthly 107 (2000), 353–357.
- S. S. Vallander, “Calculation of the Wasserstein distance between probability distributions on the line,” Theory of Probability and its Applications 18 (1974), 784–786. [Bibliographic record](https://www.mathnet.ru/php/archive.phtml?jrnid=tvp&option_lang=eng&paperid=4387&wshow=paper). Establishes the CDF L1 representation.
- [NIST, Gini mean difference](https://www.itl.nist.gov/div898/software/dataplot/refman2/auxillar/gmd.htm): background on pairwise absolute distances; the population CDF identity used here follows directly from Tonelli.
- [MAD (about median) vs. quantile-based alternatives for classical standard deviation, skewness, and kurtosis (2023)](https://www.frontiersin.org/journals/applied-mathematics-and-statistics/articles/10.3389/fams.2023.1206537/full): related measures of dispersion.
- [Simple Approximations and Interpretation of Pareto Index and Gini Coefficient Using Mean Absolute Deviations and Quantile Functions (2025)](https://www.mdpi.com/2225-1146/13/3/30): related median-deviation and quantile identities.

Search terms included bounded variance and median absolute deviation, Popoviciu Wasserstein stability, Gini mean difference and variance bounds. No exact match was identified in the initial search, but this is not an exhaustive review. In particular the stronger CDF bound follows immediately from the classical Gini identity and T²≤T on [0,1]. Treat the result as an elementary reformulation/extension, not as a novel theorem or publication-ready discovery.
