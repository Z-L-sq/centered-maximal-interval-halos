# Centered maximal halos of finite unions of intervals

**三段区间的中心极大函数** · [中文短证](pdf/Three-intervals.pdf) · [English note](pdf/More-intervals.pdf) · [离线数轴实验](demo/interval-lab.html)

在数轴上涂黑总长 20 的至多三段。若以某点为中心的区间能有至少三分之一被涂黑，就标出这个点。取 $[0,4]\cup[15,21]\cup[44,54]$，标出的点恰好覆盖 $[-2,59]$。最大总长是 **61**。

For a finite union $A$ of bounded intervals of positive total length, define

$$
H_\alpha(A)=\left\{x\in\mathbb R:\sup_{r>0}\frac{|A\cap[x-r,x+r]|}{2r}\ge\alpha\right\}.
$$

At level $1/3$, the maximum of $|H_{1/3}(A)|/|A|$ over at most three intervals is **61/20**. The example above is credited to [TheoremDB P2546, record R151](https://theoremdb.org/statements/centered-maximal-three-interval-halo/). The matching upper bound comes from four inequalities with weights 4, 3, 6 and 1.

| Scope | Evidence |
| --- | --- |
| Sharp ratio and attainment | [ThreeHalo.sharp](checks/ThreeHalo.lean) in Lean 4 |
| Stability and uniqueness | [ThreeHaloStability.lean](checks/ThreeHaloStability.lean). At total length 20 with halo length above 60, the sum of aligned endpoint errors is at most 20 times the loss from 61. The factor 20 is sharp. |
| Three intervals at any level | [中文推导与取等分类](pdf/Halo-all-levels.pdf) with rational tests. The full threshold formula is a paper proof. |
| One to nine intervals at level 1/3 | [Reduction and table](pdf/More-intervals.pdf#page=3) with [integer certificates](checks/check_many_intervals.cpp). The nine-interval value is 1751/475. |

Letting the number of intervals grow gives a lower bound of $71/19$ for the supremum of the ratios. The matching upper bound remains unresolved here.

Open the [demo](demo/interval-lab.html) locally after downloading the repository. Choose the unequal three-interval example and move the center to 27. A window of radius 30 already contains all 20 units of ink.

## Reproduce the finite checks

Use Python 3.10+ with assertions enabled, Node.js 20+ and GCC with signed 128-bit integers. The Python programs use only the standard library. From the repository root, run the following in a POSIX shell.

```sh
cd checks
python check_intervals.py --full
python check_examples.py
node verify_demo.js
g++ -O3 -std=c++17 check_many_intervals.cpp -o check_many_intervals
./check_many_intervals 9
```

[Recorded output](CHECKS.md) · [Automated checks](.github/workflows/checks.yml)

## Lean proofs

Lean 4.32.2 with Mathlib pinned to `905b95818eb32af7874a58b427f50c1711a5e96c`. Install elan and Git. Start at the repository root. The first run downloads dependencies and cached build artifacts.

```sh
export LEAN_NUM_THREADS=2
cd checks
lake exe cache get Mathlib.MeasureTheory.Measure.Lebesgue.Basic Mathlib.MeasureTheory.Measure.Real Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Tactic.Positivity
lake build
lake env leanchecker --fresh -v ThreeHalo
lake env leanchecker --fresh -v ThreeHaloStability
```

[Original Lean verification excerpt](checks/lean-verification.txt)

The original audits report only `propext`, `Classical.choice` and `Quot.sound` for the inspected statements. The automated workflow runs the finite checks. Run the commands above separately to replay Lean.

## Typesetting

Compile the [XeLaTeX source](source) twice from that directory using the matching PDF basename. The layout uses Palatino Linotype, Segoe UI and Consolas. Chinese text also uses SimSun, Microsoft YaHei and KaiTi.

## Related work by ZLsq

- [Rotation overlap of half-measure sets on the circle](https://github.com/Z-L-sq/circle-rotation-overlap)
- [Sum-free subsets of Euclidean balls](https://github.com/Z-L-sq/sum-free-euclidean-balls)
- [Symmetric subsets and the folding problem](https://github.com/Z-L-sq/symmetric-subsets-folding-lean)
