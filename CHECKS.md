# Finite verification record

Local run with Python 3.10, Node.js 24 or GCC 13 as applicable. Commands are in the [README](README.md). These checks cover the programs and data indicated below.

## check_intervals.py

```text
Exact example: [(0, 4), (15, 21), (44, 54)] -> [(-2, 59)], ratio = 61/20
Sharp examples at 773 rational thresholds checked.
Additional endpoint and spacing tests: 5411.
Exact comparisons on grid: 166375. All checks passed.
```

## check_examples.py

```text
One to nine intervals and 36 split configurations passed the direct radius test.
All 101 positions in the one-quarter family passed exact arithmetic.
All 301 stability examples passed exact arithmetic, including both orientations.
```

## verify_demo.js

```text
All 101 steps of the optimal quarter-level slider passed.
301 sharp stability examples passed.
Demo checks passed at all nine levels, 360000 center/radius comparisons.
```

## check_many_intervals.cpp

```text
All nine lower examples verified by direct interval union.
n=2 cuts=2 nodes=1 verified_leaves=1 pivots=2 result=PASS
n=3 cuts=6 nodes=5 verified_leaves=3 pivots=11 result=PASS
n=4 cuts=14 nodes=27 verified_leaves=16 pivots=67 result=PASS
n=5 cuts=30 nodes=103 verified_leaves=64 pivots=396 result=PASS
n=6 cuts=62 nodes=637 verified_leaves=421 pivots=3263 result=PASS
n=7 cuts=126 nodes=4343 verified_leaves=2994 pivots=29595 result=PASS
n=8 cuts=254 nodes=63901 verified_leaves=47203 pivots=631658 result=PASS
n=9 cuts=510 nodes=1035290 verified_leaves=788712 pivots=13757834 result=PASS
All upper bounds through n=9 verified.
```
