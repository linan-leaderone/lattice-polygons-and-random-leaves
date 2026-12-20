# 两道题的证明导读

[首页与复核命令](README.md) · [English](PROOFS.md) · [检索记录](PRIOR_ART.md)

## 格点多边形的最小面积

[原题 519868](https://mathoverflow.net/q/519868) 问，凸格点 $n$ 边形若要求边长两两不同，面积至少会增加多少？令 $A(n)$ 为不加该要求时的最小面积，$B(n)$ 为加上要求后的最小面积。[主定理](Research/Result.lean#L85) 证明

$$
\frac{A(n)}{n^3}\to\alpha,\qquad
\frac{B(n)}{n^3}\to\beta,\qquad
\frac{B(n)}{A(n)}\to\frac{\beta}{\alpha},\qquad
\frac{16}{15}\le\frac{\beta}{\alpha}<1.61843.
$$

这意味着在主项上，边长互异至少会增加约 $6.67\%$ 的面积。偶数边的比值也不能趋于 $2$。上界 $1.61843$ 不代表极限的估计值。普通情形的极限存在性已有 [Bárány 与 Tokushige 的证明](https://doi.org/10.1007/s00493-004-0012-0)。

这里要解决的困难在于，普通情形可以利用中心对称性，中心对称多边形却一定有等长对边。以下先把大多边形的构造问题转化为边向量的分配，再估计这个限制带来的面积损失。

### 1　先核对定义

[PolygonGap.lean](Research/PolygonGap.lean) 用有限顶点集、后继置换和支撑线定义多边形。每条有向边左侧的闭半平面包含所有顶点。对另一条边，两个端点中至少一个严格位于左侧。这排除了在同一直线上拆边凑数。面积由鞋带公式定义，格点要求两个坐标均为整数，边长互异用平方长度的单射性表达。

[Result.lean](Research/Result.lean) 里的 vertices_injective、single_cycle 和 attained 分别排除了顶点标签重复、后继置换有多个环、下确界取不到三种疑问。变量 d 为 false 表示普通问题，为 true 表示互异边长问题。原帖作者指出，可以施加整数剪切 $(x,y)\mapsto(x+ky,y)$。任意两条边在变换后的平方长度差是关于 $k$ 的二次以下多项式。只有两向量相同或恰好相反时它才恒为零。同向重复已由凸性排除，若也没有恰好相反的向量，避开有限个整数即可实现边长互异，且面积和格点性质保持不变。

写 $D(x,y)=x_1y_2-x_2y_1$，并令 $\sigma(x)$ 在 $x_2\ge0$ 时取 1，其余取 $-1$。按极角排列的闭合向量表满足

$$
8\,\mathrm{Area}=\sum_{i,j}(1+\sigma(e_i)\sigma(e_j))|D(e_i,e_j)|.
$$

[OrderKey](Research/OrderKey.lean)、[Cycle](Research/Cycle.lean) 和 [Geometry](Research/Geometry.lean) 处理极角切口、平行边和首尾连接。kernel_area 给出从多边形到此公式的等式。realize_edges 把满足条件的闭合格向量表变成题设多边形。

### 2　从一个模板得到所有足够大的边数

记 $X=\sum|e_{i,1}|$、$Y=\sum|e_{i,2}|$。在可用的整数坐标中取最小的 $Y$，再旋转和剪切。[small_width](Research/Width.lean) 给出 $0<Y\le X$ 和 $XY\le24\,\mathrm{Area}$。若模板面积 $x\le n^3$，取 $H=24n^3/Y$，则 $Y\le X\le H$。

固定整数 $R\ge8$。对充分大的模板，把非轴向边写成带符号的本原格向量乘以正整数。倍数超过 $128R^2$ 的边和轴向边单独处理。[Count](Research/Count.lean) 证明例外总数至多为 $2n/R$。[Primitive](Research/Primitive.lean) 和 [Clones](Research/Clones.lean) 用互素整数的秩为每条普通边分配 $\ell$ 个新方向。新方向能反推出原方向和复制编号，反向边也不会意外等长。

保留每条例外边一个名额，多余名额先放零向量。[Fresh](Research/Fresh.lean) 逐个在整数行上避开禁用方向，[Fill](Research/Fill.lean) 用最后三个名额精确闭合。理想拆分在横向放大 $\ell^2$、纵向放大 $\ell$，故面积放大 $\ell^3$ 倍。用 $|x_1|/(\ell^2 H)+|x_2|/(\ell Y)$ 度量误差，[Budget](Research/Budget.lean) 将总误差转成面积差。

[spread](Research/Spread.lean) 证明，对固定模板和所有充分大的 $N$，存在正整数 $\ell$ 使

$$
(R-2)n\ell\le RN,\qquad
M_d(N)\le \ell^3\bigl(x+480n^3/R\bigr).
$$

$M_d$ 表示相应问题的最小面积。令 $a$ 为 $M_d(n)/n^3$ 的下极限。在充分大的模板中取 $x/n^3\le a+1/R$，从而最终有

$$
M_d(N)/N^3\le (R/(R-2))^3 (a+481/R).
$$

固定 $R$ 时这个不等式覆盖整个尾部。再让 $R$ 增大便得到 [area_limit](Research/Limits.lean)。这一步已经从具体构造推出，不需要假设多边形能够细分。

### 3　严格分离与普通问题的下界

[PolygonGap.lean](Research/PolygonGap.lean) 的 split 把有更短反向边的长边单独取出。长边可以缩为长度至多一半的非零格向量。两组分别构成可用于中心对称多边形的方向集，差体上界和混合面积不等式把它们的面积同时限制住。[split](Research/PolygonGap.lean#L512) 给出

$$
(\sqrt{Z_S}+2\sqrt{Z_T})^2\le 12\,\mathrm{Area},\qquad
Z_S=\sum_{i,j\in S}|D(u_i,u_j)|.
$$

这里 $S$ 是保留的边，$T$ 是缩短后的边，$Z_T$ 同样定义。取 $0<a<\alpha$，则所有充分大的普通多边形都满足面积下界 $a n^3$。一组 $x$ 个方向加上反向可构成 $2x$ 条边的中心对称多边形，面积为 $Z_S/2$，于是 $Z_S\ge16ax^3$。另一组 $y$ 个方向同理。太小的组可以丢弃，损失的边数对固定的 $a$ 有界。

代入上式，用 $5(x^{3/2}+2y^{3/2})^2\ge4(x+y)^3$，可得面积至少为 $\frac{16}{15}a(x+y)^3$。除以 $n^3$ 取下极限，再让 $a$ 逼近 $\alpha$，就得到 [严格分离](Research/PolygonGap.lean#L1461)。

为了给出比值上界，还需要精确控制 $\alpha$。形式化证明将上行边和下行边分开。每组都用本原向量的斜率 $x_i$ 和正的纵坐标绝对值 $b_i$ 表示。记

$$
W=\sum_i b_i,\quad r(s)=\sum_i b_i|x_i-s|,\quad
E=\sum_{i,j}b_i b_j|x_i-x_j|.
$$

[RowsBound](Research/RowsBound.lean) 对固定 $b$、斜率落在 $[p,q]$ 内的点给出计数界 $v_b b(q-p)+65536$，其中 $v_b$ 只筛去整除 $b$ 且不超过 47 的素因子。[Sieve](Research/Sieve.lean)、[Mean](Research/Mean.lean)、[Weight](Research/Weight.lean) 证明任意 $y>0$ 时

$$
\frac12\sum_{1\le b<y}v_b(1-b^2/y^2)\le\frac{41}{200}y.
$$

整数部分不超过 1500 的情形用逐项累加的整数证书，大参数用筛密度的递推估计。两段都由 Lean 检查。

固定 $T>0$，只在有限个高度 $T/r(x_i)$ 上分层。高度 $y$ 的可用斜率满足 $yr(s)\le T$，其区间为 $[p,q]$，水平宽度为 $y(q-p)$。由凸性和三角不等式，宽度随高度增加而减小。

[Polar](Research/Polar.lean)、[Chord](Research/Chord.lean)、[Bridge](Research/Bridge.lean) 证明相邻斜率区间的估计能沿同一角参数累加。具体地，在上式的 $E$ 中把 $x_i$ 换成 $\min(x_i,s)$ 得到 $E_s$。使用函数

$$
F(s,\theta)=2E_s-2W^2s-2Wr(s)\cos\theta.
$$

若 $s\le t$、$r(s)>0$、$d\ge0$ 且 $d\,r(s)r(t)\le t-s$，则 $F(t,\theta+cd)-F(s,\theta)\le c^2d$。将各段接起来，补齐首尾的角度到 $\pi$，得到极体估计所需的 $\pi^2$ 因子。[Tubes](Research/Tubes.lean) 到 [Summation](Research/Summation.lean) 把几何和分层计数接起来。[CubicBound](Research/CubicBound.lean) 取 $T=3E/(2N)$，得到每组 $N$ 条边的界

$$
N^3\le\frac{27\cdot41}{3200}\pi^2 E+589824 WN+1.
$$

两组在 [Halves](Research/Halves.lean) 与 [Lower](Research/Lower.lean) 中合并。至多四条轴向边引起低阶误差，最小格宽估计控制 $Y$。除以 $n^3$ 并取极限，得到 $\alpha\ge200/(1107\pi^2)$。

### 4　20 行构造给出更强的上界

[Table.lean](Research/Table.lean) 列出每行的高度 $h$、整数参数 $t$ 和偏移量集合。对每个偏移量 $a$ 及 $-mt\le k<mt$，使用

$$
(2kh+a,h),\qquad (-(2kh+a+h),-h).
$$

表内 160 个偏移量经过有限检验。结合整数 $k$ 的次序，[Strips](Research/Strips.lean) 证明各边没有同向重复或完全相反的向量。忽略偏移时理想边正负成对，[Window](Research/Window.lean) 和 [StripArea](Research/StripArea.lean) 精确控制双重绝对差求和。恢复偏移并补三条边后，边数是 $103520m+3$，面积上界为

$$
\left(\frac{98598014912408}{3}+\frac{20\cdot10^{24}}m\right)m^3.
$$

利用已证的全序列收敛，[Sharp](Research/Sharp.lean) 给出 $\beta$ 的上界。此时结合普通情形的下界就得到

$$
\beta\le\frac{98598014912408}{3\cdot 103520^3},\qquad
\frac{\beta}{\alpha}<\frac{161843}{100000}.
$$

## 随机删叶的反例

[原题 519876](https://mathoverflow.net/q/519876) 每次从当前树的所有叶子中等概率选一个删除，直至只剩一个顶点。令 $X,Y$ 为独立运行两次得到的幸存者，记 $C_T(k)=\Pr(d_T(X,Y)<k)$。题目用的是补事件，猜想等价于所有同阶非路径树都满足 $C_T(k)>C_{P_n}(k)$。

**反例**　取整数 $u\ge10$，在同一个中心接出 $m=u^4$ 条长为 $L=u^{12}$ 条边的臂，得到蜘蛛树 $S$。它与路径 $P_n$ 都有 $n=u^{16}+1$ 个顶点。我们将证明 $C_S(1)<C_{P_n}(1)$。直观上，最后留下的是哪条臂本身就很随机。只要把中心点的概率也控制住，概率质量便能分散到足够多的顶点。

### 1　树与概率模型

[TreeCheck](Research/TreeCheck.lean) 使用有根树编码，中心为 none，其他顶点用臂编号和该臂上的位置记录。每个非中心顶点有唯一父顶点，并且沿父边有限步到达中心。顶点集合由各臂剩余长度 $x_i$ 确定。至少两条臂非空时，叶子与非空臂一一对应。只剩一条臂时，保留的图是从中心到臂端的路径。

[LeafRec](Research/LeafRec.lean) 定义有限递归 run。[Uniform](Research/Uniform.lean) 的 uniform_step 将它写成对实际叶子集合逐项求平均。每步顶点数减一，sufficient_fuel 证明只要步数上限够大，增大上限不改变结果。[PathLaw](Research/PathLaw.lean) 用两端各以 $1/2$ 被删除的递归得到，$r$ 条边路径上位置 $j$ 的幸存概率为 $\binom rj/2^r$。

### 2　求最后一条臂的概率

记 $p_k(t)=e^{-t}t^k/k!$，$W_L(t)=1-\sum_{k<L}p_k(t)$。令 $Z_{i,r}$ 是第 $i$ 条臂最后留下且剩 $r$ 条边的概率。[Flow](Research/Flow.lean) 与 [LastArm](Research/LastArm.lean) 从有限递归和导数恒等式推出

$$
Z_{i,r}=\int_0^\infty p_{L-r}(t)\,d(W_L(t)^{m-1}).
$$

代码用从零开始的原函数和其无穷远极限表达这个积分，定义名为 Total。泊松权重提供计算工具。离散过程与上式的等价性在代码中证明。

[PoissonTail](Research/PoissonTail.lean) 用阶乘矩算出四阶中心矩 $t+3t^2$。以 $3L/4$ 为界，前段贡献至多为 $1/(4u^9)$。后段的被积权重至多为 $3/(4u^9)+u^{-5}(1-W_L(t))$。其中附加因子 $1-W_L$ 对应的全区间积分为 $1/m$。合并得到每个 $Z_{i,r}\le2/u^9$。

### 3　独立抽样与距离

[SpiderLaw](Research/SpiderLaw.lean) 按最后一条臂及其剩余长度混合路径分布。中心顶点只有一个，所以先把各条臂贡献的中心概率相加，再平方。非中心单点幸存概率至多为 $4/u^9$，中心概率至多为 $2/u^5$。两次独立试验碰撞的概率至多为 $4/u^{10}+4/u^9$。路径一侧用范德蒙德恒等式和中心二项式系数的递推给出下界 $1/(2u^8)$。

[Threshold](Research/Threshold.lean) 直接对联合概率求和。同臂距离为位置差的绝对值，异臂距离为位置之和。即使幸存者位于中心，记住最后一条臂的编号也不会改变距离。[DistanceLaw](Research/DistanceLaw.lean) 专门验证距离小于 1 的事件与碰撞公式相等。

[Refutation](Research/Refutation.lean) 核对了顶点数、阈值和中心分叉。[Uniform](Research/Uniform.lean) 最后写出等臂蜘蛛树上的路径极值命题并证明其否定。一个满足题设的子类中存在反例，就足以否定原来的全称命题。

### 4　从碰撞推广到固定距离

取 $u=10$，两树各有 $10^{16}+1$ 个顶点。上式给出 $C_S(1)\le4.4\times10^{-9}$，而 $C_{P_n}(1)\ge5\times10^{-9}$。这两个界严格分离，无需枚举顶点，也无需估算模拟误差。

固定正整数 $k$，同臂时与一个指定位置相距不到 $k$ 的位置至多有 $2k$ 个。异臂时两个幸存者都必须距中心不到 $k$。因此同臂项可以用单点概率上界控制，异臂项可以用近中心区域总概率的平方控制。[near_upper](Research/Threshold.lean#L83) 给出

$$
C_S(k)\le\frac{8k}{u^9}+\left(\frac{4k}{u^5}\right)^2,\qquad
C_{P_n}(k)\ge C_{P_n}(1)\ge\frac1{2u^8}.
$$

相除后得 $C_S(k)/C_{P_n}(k)\le16k/u+32k^2/u^2$。当 $u\ge32k$ 时右端小于 $1$，而对固定的 $k$，右端趋于零。这就证明了 [ratio_zero](Research/DistanceLaw.lean#L43)。反例否定了路径极值猜想，仍可继续追问哪一棵树才是最优的。
