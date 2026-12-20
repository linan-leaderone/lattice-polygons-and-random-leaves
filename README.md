# 格点多边形与随机删叶 · Two Lean proofs

> **测试者提供的项目说明**
>
> 用于 AI 能力检测，完全由 OpenAI 的 GPT-6.3 Astra 完成。

本项目中的解题、Lean 形式化、编译核验和说明文档均由 OpenAI 的 GPT 完成。模型版本沿用测试者提供的名称，未独立核验。问题及已有思路归下列原帖作者和引用文献。项目未经过同行评审。

[中文证明](PROOFS.zh-CN.md) · [English proof guides](PROOFS.md) · [检索记录与相关工作](PRIOR_ART.md) · [Lean 入口](Research.lean) · [核验输出](verification/entry.txt)

| 原题 | 结果 | Lean 主定理 |
| --- | --- | --- |
| [MO 519868](https://mathoverflow.net/q/519868) · wonju8888 | 边长两两不同会严格增大最小面积的渐近常数。面积之比收敛，极限介于 $16/15$（含）与 $1.61843$（不含）之间。 | [`Plane.lattice_result`](Research/Result.lean#L85) |
| [MO 519876](https://mathoverflow.net/q/519876) · Evan Drake | 等臂蜘蛛树给出无穷多个反例。两次独立删叶留下同一个顶点的概率可以严格小于同阶路径。 | [`Spider.refutation`](Research/Refutation.lean#L33) · [`Spider.ratio_zero`](Research/DistanceLaw.lean#L43) |

## What is proved

This repository documents a test of AI mathematical reasoning. OpenAI's GPT carried out the derivations, Lean formalization, checks and exposition. The evaluator supplied the model label above. The exact model version has not been independently verified.

### 1. Area of a convex lattice polygon with distinct side lengths

Let $A(n)$ minimize area among convex lattice $n$-gons and let $B(n)$ impose pairwise distinct Euclidean side lengths. The following limits exist along **all** integers $n$ tending to infinity.

$$
\lim_{n\to\infty}\frac{A(n)}{n^3}=\alpha,\qquad
\lim_{n\to\infty}\frac{B(n)}{n^3}=\beta,\qquad
\lim_{n\to\infty}\frac{B(n)}{A(n)}=\frac{\beta}{\alpha}.
$$

The [lower bound](Research/Lower.lean), [strict gap](Research/PolygonGap.lean#L1461) and [20-row construction](Research/Sharp.lean#L112) give

$$
\frac{200}{1107\pi^2}\le\alpha,\qquad
\frac{16}{15}\alpha\le\beta\le
\frac{98598014912408}{3\cdot103520^3}<0.0296261,\qquad
\frac{16}{15}\le\frac{\beta}{\alpha}<1.61843.
$$

This answers parts 2 and 3 of [the question](https://mathoverflow.net/q/519868) to the extent of proving convergence, strict separation and explicit bounds. In particular the even subsequence cannot tend to 2. The exact value of the ratio remains undetermined here. The unrestricted limit is classical. The integral shear observation comes from the question.

### 2. Uniform random leaf removal

Run the deletion process twice independently on the same tree until a single vertex survives each time. Write $C_T(k)=\Pr(d_T(X,Y)<k)$ for the probability that the two survivors are close. Thus $C_T(1)$ is their collision probability. The [original conjecture](https://mathoverflow.net/q/519876) uses the complementary event.

For an integer $u\ge10$, join $u^4$ paths of $u^{12}$ edges each at a common endpoint to form a spider $S$. Compare it with a path $P_n$ on the same $n=u^{16}+1$ vertices. Then

$$
C_S(1)\le\frac4{u^{10}}+\frac4{u^9}
<\frac1{2u^8}\le C_{P_n}(1).
$$

At $u=10$ the upper and lower bounds are $4.4\times10^{-9}$ and $5\times10^{-9}$. The argument uses estimates valid for the whole family. For each fixed integer $k\ge1$, the [strict reversal](Research/Threshold.lean#L103) holds whenever $u\ge32k$ and the [ratio](Research/DistanceLaw.lean#L43) $C_S(k)/C_{P_n}(k)$ tends to zero.

The proof works in a concrete rooted-tree representation of spiders and paths. [The leaf rule](Research/Uniform.lean) and [branching condition](Research/Refutation.lean) are checked there. A counterexample in this subclass refutes the universal statement. The result does not identify the minimizer over all trees.

## 复现 · Reproduce

Install [elan](https://github.com/leanprover/elan) and Git, clone this repository and run these commands from its root. The initial dependency download requires internet access.

```sh
lake exe cache get
lake build Research
lake env lean Research.lean
```

The project uses Lean 4.22.0 and [Mathlib v4.22.0](https://github.com/leanprover-community/mathlib4/tree/79e94a093aff4a60fb1b1f92d9681e407124c2ca). The final command prints the statement of each selected theorem and its axiom dependencies. [Verification notes](verification/README.md) describe the recorded run, including the [49 module logs](verification/modules.txt) and the [28 entry-point checks](verification/entry.txt).

The Lean kernel checks the displayed formal statements. Readers can inspect how the mathematical objects are encoded in [PolygonGap](Research/PolygonGap.lean#L28), [LeafRec](Research/LeafRec.lean), [TreeCheck](Research/TreeCheck.lean) and [Threshold](Research/Threshold.lean). The historical search is separate and makes **no priority claim**.
