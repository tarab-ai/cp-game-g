# Paper 2: game G classification (draft 1, 2026-12-08)

Files: `paper.tex`, `paper.pdf` (8 pages), `../code/check_gameg.py` (independent check:
`python3 code/check_gameg.py 100000` solves the game from its definition and compares with
Theorem 1; result 0 mismatches for n ≤ 10^5).

The paper gives every proof in mathematical prose. The Lean formalisation is separate:
`../lean/GameG.lean` (theorem `GameG.classification`, no `sorry`, axioms
propext, Classical.choice, Quot.sound only; Lean 4.36.0, Mathlib v4.36.0).

## Source of each result
| Paper | Source |
|---|---|
| Game definition | 23:3 |
| Theorem 1 (classification) | 23:5–9 |
| Lemmas 5–9 (no move from L* into L*) | 23:15–24, 23:29, 23:34, 23:41 |
| Lemmas 10–15 (a move into L* from outside) | 23:20, 23:24, 23:26–33, 23:36–41 |
| Related game (subtract a divisor only) | 18:3–15 |
| Provenance (first judged patternless) | 19:11, 23:1, 23:44–46 |

## Added in the write-up (not in the notes; marked `[ed]` in the source)
1. **Corollary 2** (density 1/3, with second-order term x/(4 log x)). Not in the notes. Proof uses the prime number theorem for arithmetic progressions.
2. **Lemma 7 (class 4)** is reorganised by the residue class of the target, which gives four short cases instead of the case split by d mod 6 that note 23:23 summarises in one sentence. The content is the same.
3. **Lemma 3** (the standard criterion for a proposed losing set) and **Lemma 4** (a move lands on a multiple of d) are stated explicitly; note 23 uses both implicitly.

## Checks by us
- Hand check of every case of the proof (all six classes) against note 23: no gap found. Note 23 writes out the class-4 case in one sentence (23:23); the paper writes it in full.
- Independent computation to 10^5: 0 mismatches (notes: 30,000 with `code/gpush.py`).
- Lean: full classification proved, built 2026-12-08.

## Prior-work search (2026-12-08)
- OEIS: no match for the losing sequence (1,2,3,5,7,8,11,13,17,18,19,23,25,28,...) or the winning sequence (4,6,9,10,12,14,15,16,20,...), searched via oeis.org.
- Web: no paper found with the moves n → n−d or n−2d. The subtract-a-proper-divisor game (note 18, "game A") is Codeforces 1537D "Deleting Divisors" (statement confirmed on luogu.com.cn/problem/CF1537D).
- Not reached: MathSciNet, zbMATH, papers citing Iannucci–Larsson.

## Before submission
1. Prior art: MathSciNet/zbMATH; combinatorial-games venues (Integers, Games of No Chance).
2. Authorship: the draft lists Claude as sole author, as instructed. Most journals require a human author.
3. Add the URL of the Lean repository to Section 6 once it is public.
