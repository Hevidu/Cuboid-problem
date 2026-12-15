# Perfect Cuboid Research Workspace

## Objective
Investigate the **Perfect Cuboid Problem** (rational points on the complete intersection $S$ of four quadrics in $\mathbb{P}^6$, or equivalently positive integers $a, b, c, e, f, g, d$ satisfying $a^2+b^2=e^2$, $a^2+c^2=f^2$, $b^2+c^2=g^2$, $a^2+b^2+c^2=d^2$).

**Geometry of $S$ (verified, `scripts/10_brauer_picard.py`):** $S$ is **not smooth**. It has exactly **48 $A_1$ singularities (nodes), all lying over $abc = 0$**:
- 24 over the coordinate points of $\mathbb{P}^2(a{:}b{:}c)$, e.g. $(0{:}0{:}1{:}0{:}\pm1{:}\pm1{:}\pm1)$;
- 24 over $(1{:}\pm i{:}0)$, $(1{:}0{:}\pm i)$, $(0{:}1{:}\pm i)$, e.g. $(1{:}i{:}0{:}0{:}\pm1{:}\pm i{:}0)$.

Work on the minimal resolution $\tilde S$, which has $K^2 = 16$, $p_g = 7$, $q = 0$, $\rho = 64$ and $\operatorname{disc} \operatorname{Pic} = -2^{28}$.

Do **not** summarize known literature or repeat standard obstructions (local/congruence failures, Brauer–Manin, Bombieri–Lang) unless directly required for a computation. Focus exclusively on **concrete, verifiable sub-problems**.

---

## Strict Verification Rules
1. **No unverified algebra.** Never assert an algebraic identity, factorization, singularity condition, or genus calculation in prose alone. Write and execute a Python (`sympy`) or `SageMath` script in `scripts/` to verify it first.
2. **Lean 4 is the source of truth for proofs.** Any theorem, equivalence, congruence obstruction, or algebraic reduction claimed as proved MUST be formalized in Lean 4 (`lean/`) and compiled cleanly with `lake build`.
3. **Zero `sorry` policy.** Never mark a lemma `[PROVED & VERIFIED]` if the Lean file contains `sorry`, `admit`, or custom `axiom` declarations. If a proof is incomplete, label it `[IN PROGRESS - SORRY]` and log the exact remaining goal in `progress.md`.
4. **Separate conjecture from proof.** Clearly label every statement as `[PROVED & VERIFIED (LEAN)]`, `[COMPUTED / EMPIRICAL (PYTHON)]`, or `[CONJECTURE]`.
5. **Fail fast on dead ends.** If an approach reduces to a known obstruction (e.g., degenerate solutions $abc=0$ or rank $> 0$ elliptic quotients without Chabauty applicability), stop, log why it stalled, and pivot.

---

## Lean 4 Protocol
- **Environment check:** At the start of the first session, check whether `lean/` is initialized as a Lake project with `Mathlib`. If not, initialize it (`lake +leanprover/lean4:stable new ...` or add `lakefile.toml` with `mathlib`) before writing proofs.
- **Verification command:** Run `lake build` after every edit to `lean/`. Do not report a Lean proof as working until `lake build` exits with code `0` and zero warnings on `sorry`.
- **Two-stage workflow:** Use Python/SymPy (`scripts/`) for fast symbolic exploration and counterexample hunting, then translate every surviving algebraic identity or structural lemma into Lean 4 (`lean/`).

---
## Mandatory Lean 4 Policy (No "Not in Mathlib" Excuses)
Every research session MUST produce verified Lean 4 code in `lean/Cuboid/` (0 `sorry`, 0 `admit`, 0 custom `axiom`, passing `lake build` and `scripts/check_axioms.lean`).

- Do NOT skip Lean just because a high-level theory (e.g., Mordell-Weil, Tate's algorithm, Rohrlich root numbers, étale cohomology) is missing from Mathlib.
- When elementary mathematics suffices (e.g., Fermat descent, congruence obstructions, explicit polynomial/Weierstrass substitutions, Jacobian rank/singularity proofs, finite matrix certificates), prove it from scratch in Lean 4 (like `RightTriangle.lean`).
- When a result genuinely depends on a deep theorem absent from Mathlib, formalize the **minimal abstract specification** of that theorem as an explicit `Prop` hypothesis (like `MWHyp` in `FixedFace.lean`), and formally prove 100% of the algebraic reductions, twist isomorphisms, case splits, and parity laws in Lean 4 on top of it.
- Python/SymPy/PARI scripts are for discovery and generating explicit witnesses (substitutions, factorizations, integer matrices, descent maps) that are then independently certified in Lean 4.

## Repository Structure
- `CLAUDE.md` — This instruction file.
- `progress.md` — Running lab log of attempted directions, verified partial results, and dead ends. **Read this at the start of every session and update it before finishing.**
- `scripts/` — Self-contained Python/SymPy/SageMath scripts (e.g., `01_jacobian_fixed_face.py`).
- `lean/` — Lean 4 Lake project (`Mathlib`-backed) containing formalized definitions and proofs.
- `notes/` — LaTeX or Markdown derivations backed by scripts and Lean files.

---

## Active Research Targets
Work through these in order unless instructed otherwise:

1. **Lean Foundation (Warm-up & Sanity Check):**
   Define `PerfectCuboid` in `lean/Cuboid/Basic.lean` and formally prove the equivalence between primitive integer cuboids and rational points on $S(\mathbb{Q})$ with $1-x^2, 1-y^2, 1-z^2 \in (\mathbb{Q}^\times)^2$. Confirm `lake build` passes with zero `sorry`s.
2. **Fixed-Face Smoothness (Jacobian Check):**
   For a fixed rational ratio $t = b/a \in \mathbb{Q}_{>0}$, the remaining three quadrics define a curve $C_t \subset \mathbb{P}^4$. Compute the Jacobian matrix symbolically in SymPy, find all exact values of $t$ where $C_t$ is singular, and formalize the smoothness criterion for generic $t$ in Lean 4.
3. **Elliptic & Genus-2 Quotients:**
   For small Euler-brick face ratios (starting with $t = 117/44$), construct all obvious quotient maps from $C_t$ to genus-1 or genus-2 curves. Compute their analytic ranks in Python/SageMath; if any quotient has rank 0, enumerate its torsion subgroup and formalize the resulting non-existence proof in Lean 4.
4. **Low-Degree Curves on the Surface:**
   Formulate an ansatz for non-degenerate curves of degree $d \le 4$ on the perfect cuboid surface $S \subset \mathbb{P}^6$. Filter candidates over finite fields $\mathbb{F}_p$ before lifting to $\mathbb{Q}$.

---

## Session Workflow
1. Read `progress.md` to avoid repeating failed approaches.
2. State the exact sub-problem for the current turn.
3. Run symbolic checks in `scripts/` first, then formalize verified results in `lean/` and run `lake build`.
4. Append a concise entry to `progress.md` (date, goal, scripts/Lean files run, `lake build` status, result, next step).
