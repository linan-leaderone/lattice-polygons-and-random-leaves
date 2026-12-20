# 检索记录与相关工作 · Related work

**2026-12-20 UTC.** 本次检索没有找到更早公开、完整覆盖下列两项结果的证明。两道题均在检索当天发布，新内容可能还没有进入索引。这里没有主张全球首解或首次形式化。时间按 UTC 记录，链接所指页面可能继续更新。

The search found no earlier public proof covering either precise result below. Both questions appeared on the date of this search. Search engines can miss new posts, unpublished manuscripts and results expressed in different terminology. This record makes no assertion of priority.

## Convex lattice polygons

[wonju8888, MathOverflow 519868](https://mathoverflow.net/q/519868), posted 2026-12-20 at 09:52 UTC. The question supplies the shear argument and reports small examples. No claim is made here for discovering that reduction or validating the reported finite search.

- [R. J. Simpson, *Convex lattice polygons of minimum area* (1990)](https://doi.org/10.1017/S0004972700028525) studies the classical problem. Central symmetry for even order creates pairs of equal side lengths.
- [I. Bárány and N. Tokushige, *The minimum area of convex lattice n-gons* (2004)](https://doi.org/10.1007/s00493-004-0012-0) prove convergence in the unrestricted problem. The numerical value suggested there for the unrestricted limit is not used in our estimates.
- [P. Kagey, *Open problem collection*, problem 94](https://www.gathering4gardner.org/g4g14gift/G4G14-PeterKagey-OpenishProblems.pdf#page=95) lists related variants, including perimeter and symmetry constraints.

The comparison sought here concerns **area** under **pairwise distinct Euclidean side lengths**. We give convergence, a strict gap and explicit ratio bounds. These address the quantitative parts of the question. They do not determine the exact limit or settle the historical question of every prior occurrence of the variant.

## Survivors of uniform leaf removal

[Evan Drake, MathOverflow 519876](https://mathoverflow.net/q/519876), posted 2026-12-20 at 15:38 UTC. The question credits an AI model with proposing the conjecture. This is separate from the evaluation documented in this repository.

- [Y. Métivier and N. Saheb, *Probabilistic analysis of an election algorithm in a tree* (CAAP 1994)](https://doi.org/10.1007/BFb0017485) is the source cited by the question for the election process.
- [*Election algorithms with random delays in trees*](https://arxiv.org/abs/1507.04909) gives related probability methods for tree elections. The distribution depends on the timing rule. Here every current leaf has the same probability of deletion.
- The [Anaxia community index](https://github.com/anaxia-research/anaxia/blob/c6e8e3d5de45c9b21cec77fdb2e13f2300dc0d4e/docs/RESEARCH-RADAR.md) lists the question under “Mathematics community questions”. Its row records answer status. It gives no counterexample or proof.

The extremal quantity here uses **two independent runs** and the distance between their survivors. The proof refutes the conjecture. It does not determine the optimizing trees or address the separate model of uniformly sampled vertices.

## Search scope

The [question metadata](https://api.stackexchange.com/2.3/questions/519868;519876?site=mathoverflow&pagesize=100), [answers](https://api.stackexchange.com/2.3/questions/519868;519876/answers?site=mathoverflow&pagesize=100) and [comments](https://api.stackexchange.com/2.3/questions/519868;519876/comments?site=mathoverflow&pagesize=100) were checked through the Stack Exchange API at 20:15 UTC. Both threads had zero answers and zero comments. These links return live data.

Searches included MathOverflow and Mathematics Stack Exchange, public GitHub code, general web and arXiv searches, Crossref, OpenAlex, DataCite, Zenodo, [Hexagon](https://hexagonmath.org), [Is it solved?](https://isitsolved.com) and [Left to Solve](https://lefttosolve.com/research). Search depth varies by index. Selected terms for reproducing the search include the original titles, both question numbers, both long and short MathOverflow URLs and the following combinations.

| Topic | Additional search terms |
| --- | --- |
| Geometry | `convex lattice polygon`, `minimum area`, `distinct side lengths`, `no antipodal edges`, `Bárány Tokushige` |
| Probability | `random leaf removal`, `survivor`, `collision probability`, `path`, `spider`, `tree election`, `Métivier Saheb` |

The theorem statements and proof guides are original descriptions of the arguments in this repository. Source questions and background work are credited above. This project has not undergone independent peer review.
