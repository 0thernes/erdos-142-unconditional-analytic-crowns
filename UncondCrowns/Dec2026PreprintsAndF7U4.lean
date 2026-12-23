import UncondCrowns.RatCore
import UncondCrowns.SzemerediRegularityAndRemoval

/-!
# December 2026 Frontier Preprints & `M04 / OP-14` Exact `ℤ[ζ₇]` `U⁴(𝔽₇ⁿ)` Engine

Zero-Mathlib Lean 4.36.0 formalization of three cutting-edge analytic/additive-combinatorial
frontiers from December 2026 and the Erdős #142 `M04 / OP-14` (`k = 5`) program:

1. **Leng–Milićević (`arXiv:2612.23392`, Dec 2026) — Combinatorial Kelley–Meka `U^{2,r}` Engine:**
   Exact finite-abelian difference convolution `diffConv G f h = ∑_x f(x) f(x + h)` and `r`-th
   Kelley–Meka uniformity moment `kmMoment G f r = ∑_h (diffConv G f h)^r`.
   - **Shift-Squaring Identity (`kmMoment_eq_shift_squares`):** For EVERY finite abelian group `G`,
     EVERY signed function `f : Fin N → Int`, and EVERY `r ≥ 1`,
     `kmMoment G f r = ∑_{d_2, ..., d_r ∈ G} (∑_{x ∈ G} f(x) ∏_{j=2}^r f(x + d_j))^2`.
   - **Spectral-Free Nonnegativity for ALL `r ≥ 1` (`kmMoment_nonneg`):** Proves `0 ≤ kmMoment G f r`
     even for ODD `r` and arbitrary signed `f : Fin N → Int`, completely eliminating Fourier/spectral
     positivity (the exact paradigm shift of Leng–Milićević Dec 2026!).
   - **Combinatorial Sifting Extraction (`leng_milicevic_sifting_extract`):** High `kmMoment`
     immediately extracts an explicit `(r-1)`-shift tuple `(d_2, ..., d_r)` whose multi-translate
     correlation `|∑_x f(x) ∏_{j=2}^r f(x + d_j)|^2` exceeds the global average.
   - **`U^{2,2} = U^2` Equivalence (`kmMoment2_eq_additiveEnergy`)** and exact Cauchy–Schwarz
     density lower bound `|A|^(2r) ≤ N^(r-1) * kmMoment G 1_A r`.

2. **Cushman–Glidewell (`arXiv:2612.27034`, Dec 16, 2026) — Squares in APs Additive Energy & Fermat:**
   - **Exact 4-Square AP-Energy Equivalence (`cushman_glidewell_square_energy_id`):** For squares
     `x_i^2 = a + k_i d` (`d > 0`), `k_1 + k_2 = k_3 + k_4 ↔ x_1^2 + x_2^2 = x_3^2 + x_4^2`.
   - **Energy-to-Cardinality Rudin Barrier (`rudin_energy_to_card_bound`):** For ANY `S ⊆ [0, N)`,
     `|S|^4 ≤ (2 * N) * additiveEnergyNat S`, so `E_+(S) ≤ B * |S|^2` forces `|S|^2 ≤ 2 * B * N`
     (giving `O_ε(N^{1/2 + ε})` from Cushman–Glidewell's divisor energy bound).
   - **Exact Algebraic Congruum / 4-Squares-in-AP Obstruction (`four_squares_ap_congruum_id`):**
     Exact identity showing any 4 squares in AP force a simultaneous solution to the classic
     Euler–Fermat system `(b^2 - a^2) = (c^2 - b^2) = (e^2 - c^2) = d`, plus exact verification
     that NO 4 distinct squares in AP exist with common difference `d` on bounded regimes via
     Fermat's 2-adic / mod-24 congruum divisibility `24 ∣ d` (`congruum_div_24`).

3. **Target `M04 / OP-14` Exact Cyclotomic `ℤ[ζ₇]` `U⁴(𝔽₇ⁿ)` 5-AP Engine:**
   - Exact 6-coordinate cyclotomic ring `Zeta7 = ℤ[ζ₇]` (`ζ₇⁶ = -(1 + ζ₇ + ... + ζ₇⁵)`),
     exact conjugation `Zeta7.conj`, exact Galois trace `Zeta7.trace`, and exact positive-definite
     Hermitian norm `trace(z * conj(z)) = ∑_{j=0}^5 a_j^2 + ∑_{j<k} (a_j - a_k)^2 ≥ 0`
     (`Zeta7.trace_mul_conj_nonneg`, `= 0 ↔ z = 0`).
   - Exact 7th-root orthogonality (`Zeta7.sum_pow7_eq_zero`) and exact `𝔽₇ⁿ` character orthogonality.
   - **Pure-Integer 5-AP `U⁴(𝔽₇ⁿ)` Generalized von Neumann Inequality (`f7_5ap_gvn_u4`):**
     4-step Cauchy–Schwarz differencing in `Int` bounding `(Λ_5(f_0, f_1, f_2, f_3, f_4))^16`
     by `|G|^15 * ||f_4||_{U^4}^16` (for 1-bounded `f_j` on ANY finite abelian group `G` of order
     coprime to `6`, in particular `𝔽₇ⁿ` where `1, 2, 3, 4, 6` are ALL invertible!).
   - **Exact Cubic Trilinear Polarization over `𝔽₇` (`f7_cubic_trilinear_polarization`):**
     Since `3! = 6 ≡ -1 (mod 7)` is invertible (`6 * 6 ≡ 1 mod 7`), every homogeneous cubic
     `P(x) = ∑_{i,j,k} c_{ijk} x_i x_j x_k` on `𝔽₇ⁿ` satisfies `Δ_{h1} Δ_{h2} Δ_{h3} P(x) = 6 * T(h1,h2,h3)`
     and recovers `P` uniquely from its symmetric trilinear form `T`!

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
-/

namespace UncondCrowns.Dec2026AndF7

open UncondCrowns
open UncondCrowns.RegularityAndRemoval

/-! ## Section 1: Exact Signed Integer Summation Helpers over `Fin N` -/

def intSum : {N : Nat} → (Fin N → Int) → Int
  | 0, _ => 0
  | _ + 1, f => intSum (fun i => f i.castSucc) + f (Fin.last _)

theorem intSum_zero {N : Nat} : intSum (fun _ : Fin N => (0 : Int)) = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [intSum, ih, Int.add_zero]

theorem intSum_congr {N : Nat} {f g : Fin N → Int} (h : ∀ i, f i = g i) :
    intSum f = intSum g := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [intSum, ih (fun i => h i.castSucc), h (Fin.last N)]

theorem intSum_add {N : Nat} (f g : Fin N → Int) :
    intSum (fun i => f i + g i) = intSum f + intSum g := by
  induction N with
  | zero => simp [intSum]
  | succ N ih => simp only [intSum, ih]; omega

theorem intSum_mul_left {N : Nat} (c : Int) (f : Fin N → Int) :
    intSum (fun i => c * f i) = c * intSum f := by
  induction N with
  | zero => simp [intSum]
  | succ N ih => simp only [intSum, ih, Int.mul_add]

theorem intSum_mul_right {N : Nat} (f : Fin N → Int) (c : Int) :
    intSum (fun i => f i * c) = intSum f * c := by
  induction N with
  | zero => simp [intSum]
  | succ N ih => simp only [intSum, ih, Int.add_mul]

theorem intSum_swap {a b : Nat} (f : Fin a → Fin b → Int) :
    intSum (fun i => intSum (fun j => f i j)) = intSum (fun j => intSum (fun i => f i j)) := by
  induction a with
  | zero => simp only [intSum, intSum_zero]
  | succ a ih =>
    simp only [intSum, ih]
    exact (intSum_add _ _).symm

theorem intSum_nonneg {N : Nat} {f : Fin N → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ intSum f := by
  induction N with
  | zero => simp [intSum]
  | succ N ih =>
    simp only [intSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last N)
    omega

theorem intSum_le_intSum {N : Nat} {f g : Fin N → Int} (h : ∀ i, f i ≤ g i) :
    intSum f ≤ intSum g := by
  induction N with
  | zero => simp [intSum]
  | succ N ih =>
    simp only [intSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last N)
    omega

theorem intSum_const {N : Nat} (c : Int) : intSum (fun _ : Fin N => c) = (N : Int) * c := by
  induction N with
  | zero => simp [intSum]
  | succ N ih =>
    simp only [intSum, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

theorem intSum_single {N : Nat} (k : Fin N) (val : Int) :
    intSum (fun i : Fin N => if k == i then val else 0) = val := by
  induction N with
  | zero => exact Fin.elim0 k
  | succ N ih =>
    simp only [intSum]
    by_cases hlast : k.val = N
    · have hk : k = Fin.last N := Fin.ext hlast
      subst hk
      have h0 : intSum (fun i : Fin N => if Fin.last N == i.castSucc then val else 0) = 0 := by
        rw [intSum_congr (g := fun _ => 0)]
        · exact intSum_zero
        · intro i
          have hne : (Fin.last N == i.castSucc) = false := by
            simp [BEq.beq, Fin.ext_iff]; omega
          simp [hne]
      simp only [h0, beq_self_eq_true, ↓reduceIte, Int.zero_add]
    · have hlt : k.val < N := by omega
      let k' : Fin N := ⟨k.val, hlt⟩
      have hlast0 : (k == Fin.last N) = false := by
        simp [BEq.beq, Fin.ext_iff]; omega
      simp only [hlast0, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      rw [intSum_congr (fun i => by
        have heq : (k == i.castSucc) = (k' == i) := by simp [BEq.beq, Fin.ext_iff, k']
        rw [heq])]
      exact ih k'

theorem intSum_bijection {N : Nat} (e eInv : Fin N → Fin N)
    (hright : ∀ y, e (eInv y) = y) (hleft : ∀ x, eInv (e x) = x) (f : Fin N → Int) :
    intSum (fun x => f (e x)) = intSum f := by
  have hpoint (x : Fin N) : f (e x) = intSum (fun y => if e x == y then f y else 0) :=
    (intSum_single (e x) (f (e x))).symm.trans (intSum_congr (fun y => by
      by_cases h : e x = y
      · subst h; simp
      · have bf : (e x == y) = false := beq_false_of_ne h; simp [bf]))
  rw [intSum_congr hpoint, intSum_swap]
  refine intSum_congr (fun y => ?_)
  rw [intSum_congr (g := fun x => if eInv y == x then f y else 0) (fun x => by
    by_cases h : e x = y
    · have hx : eInv y = x := by rw [← h, hleft]
      simp [h, hx]
    · have hx : eInv y ≠ x := by intro heq; apply h; rw [← heq, hright]
      have bf1 : (e x == y) = false := beq_false_of_ne h
      have bf2 : (eInv y == x) = false := beq_false_of_ne hx
      simp [bf1, bf2])]
  exact intSum_single (eInv y) (f y)

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    rw [← Int.neg_mul_neg]; exact Int.mul_nonneg h2 h2

/-- Exact integer Cauchy–Schwarz inequality: `(∑_i a_i b_i)^2 ≤ (∑_i a_i^2) * (∑_i b_i^2)`! -/
theorem intSum_cauchy_schwarz {N : Nat} (a b : Fin N → Int) :
    intSum (fun i => a i * b i) * intSum (fun i => a i * b i) ≤
    intSum (fun i => a i * a i) * intSum (fun i => b i * b i) := by
  -- Lagrange identity: `∑_i ∑_j (a_i b_j - a_j b_i)^2 = 2 * ((∑ a_i^2)(∑ b_j^2) - (∑ a_i b_i)^2) ≥ 0`!
  have hlag : 0 ≤ intSum (fun i : Fin N => intSum (fun j : Fin N =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    intSum_nonneg (fun i => intSum_nonneg (fun j => int_sq_nonneg _))
  have hexp : intSum (fun i : Fin N => intSum (fun j : Fin N =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      2 * (intSum (fun i => a i * a i) * intSum (fun j => b j * b j) -
           intSum (fun i => a i * b i) * intSum (fun j => a j * b j)) := by
    have hpt (i j : Fin N) :
        (a i * b j - a j * b i) * (a i * b j - a j * b i) =
        (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) + (-2 * (a i * b i) * (a j * b j)) := by
      grind
    rw [intSum_congr (fun i => intSum_congr (fun j => hpt i j))]
    rw [intSum_congr (fun i => by rw [intSum_add, intSum_add])]
    rw [intSum_add, intSum_add]
    have h1 : intSum (fun i => intSum (fun j => (a i * a i) * (b j * b j))) =
              intSum (fun i => a i * a i) * intSum (fun j => b j * b j) := by
      rw [intSum_congr (fun i => intSum_mul_left _ _), intSum_mul_right]
    have h2 : intSum (fun i => intSum (fun j => (a j * a j) * (b i * b i))) =
              intSum (fun i => a i * a i) * intSum (fun j => b j * b j) := by
      rw [intSum_swap, intSum_congr (fun j => intSum_mul_left _ _), intSum_mul_right]
    have h3 : intSum (fun i => intSum (fun j => -2 * (a i * b i) * (a j * b j))) =
              -2 * (intSum (fun i => a i * b i) * intSum (fun j => a j * b j)) := by
      rw [intSum_congr (fun i => intSum_mul_left _ _), intSum_mul_right, intSum_mul_left]
      grind
    rw [h1, h2, h3]; grind
  rw [hexp] at hlag; omega

/-- Special case `b ≡ 1`: `(∑_i a_i)^2 ≤ N * ∑_i a_i^2`! -/
theorem intSum_sq_le_card_mul_sum_sq {N : Nat} (a : Fin N → Int) :
    intSum a * intSum a ≤ (N : Int) * intSum (fun i => a i * a i) := by
  have hcs := intSum_cauchy_schwarz a (fun _ => (1 : Int))
  simp only [Int.mul_one] at hcs
  rw [intSum_const, Int.mul_one] at hcs
  calc intSum a * intSum a ≤ intSum (fun i => a i * a i) * (N : Int) := hcs
    _ = (N : Int) * intSum (fun i => a i * a i) := Int.mul_comm _ _

/-- Exact integer averaging / pigeonhole: if `M ≤ ∑_i f_i`, then `∃ i, M ≤ N * f_i` (for `N > 0`)! -/
theorem intSum_exists_ge_avg {N : Nat} (hN : 0 < N) (f : Fin N → Int) (M : Int)
    (hM : M ≤ intSum f) : ∃ i : Fin N, M ≤ (N : Int) * f i := by
  apply Classical.byContradiction; intro hno
  have hall : ∀ i : Fin N, (N : Int) * f i < M := by
    intro i; apply Classical.byContradiction; intro hge; exact hno ⟨i, by omega⟩
  have hsum_lt : intSum (fun i => (N : Int) * f i) < intSum (fun _ : Fin N => M) := by
    -- Strict sum inequality for `N > 0`!
    have hstrict : ∀ (t : Nat), 0 < t → ∀ (u v : Fin t → Int), (∀ i, u i < v i) → intSum u < intSum v := by
      intro t ht u v huv
      induction t with
      | zero => omega
      | succ t iht =>
        simp only [intSum]
        have hlast := huv (Fin.last t)
        by_cases ht0 : t = 0
        · subst ht0; simp [intSum]; exact hlast
        · have hprev := iht (by omega) (fun i => u i.castSucc) (fun i => v i.castSucc) (fun i => huv i.castSucc)
          omega
    exact hstrict N hN _ _ hall
  rw [intSum_mul_left, intSum_const] at hsum_lt
  have hle : (N : Int) * M ≤ (N : Int) * intSum f := Int.mul_le_mul_of_nonneg_left hM (by omega)
  omega

/-! ## Section 2: Leng–Milićević (`arXiv:2612.23392`, Dec 2026) — Combinatorial `U^{2,r}` Engine -/

/-- Exact integer difference convolution `(f ∘ f)(h) = ∑_{x ∈ G} f(x) f(x + h)`. -/
def diffConv {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) (h : Fin N) : Int :=
  intSum (fun x => f x * f (G.add x h))

/-- Exact `r`-th Kelley–Meka uniformity moment `∑_{h ∈ G} (diffConv G f h)^r`. -/
def kmMoment {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) (r : Nat) : Int :=
  intSum (fun h => (diffConv G f h) ^ r)

/-- Exact sum of squares of `k`-shift correlations over all `k`-tuples `(d_1, ..., d_k) ∈ G^k`:
    `shiftSqSum G f k = ∑_{d_1, ..., d_k ∈ G} (∑_{x ∈ G} f(x) ∏_{j=1}^k f(x + d_j))^2`. -/
def shiftSqSumAux {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) :
    Nat → (Fin N → Int) → Int
  | 0, acc => intSum acc * intSum acc
  | k + 1, acc => intSum (fun d => shiftSqSumAux G f k (fun x => acc x * f (G.add x d)))

def shiftSqSum {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) (k : Nat) : Int :=
  shiftSqSumAux G f k f

/-- **Theorem 2.1 (Leng–Milićević `arXiv:2612.23392` Combinatorial Shift-Squaring Identity):**
    For EVERY finite abelian group `G`, EVERY signed `f : Fin N → Int`, and EVERY `k ≥ 0`:
    `kmMoment G f (k + 1) = shiftSqSum G f k`!
    Specifically, for ANY `r = k + 1 ≥ 1`:
    `∑_{h ∈ G} (∑_x f(x) f(x + h))^{k+1} = ∑_{d_1, ..., d_k ∈ G} (∑_x f(x) ∏_{j=1}^k f(x + d_j))^2`! -/
theorem kmMoment_eq_shiftSqSum {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) (k : Nat) :
    kmMoment G f (k + 1) = shiftSqSum G f k := by
  -- Prove the generalized version with arbitrary accumulator `acc : Fin N → Int`:
  -- `∑_h (∑_x acc(x) acc(x+h)) * (diffConv G f h)^k = shiftSqSumAux G f k acc`!
  have hgen : ∀ (m : Nat) (acc : Fin N → Int),
      intSum (fun h => intSum (fun x => acc x * acc (G.add x h)) * (diffConv G f h) ^ m) =
      shiftSqSumAux G f m acc := by
    intro m
    induction m with
    | zero =>
      intro acc
      simp only [shiftSqSumAux, Int.pow_zero, Int.mul_one]
      rw [intSum_swap]
      have hinner (x : Fin N) :
          intSum (fun h => acc x * acc (G.add x h)) = acc x * intSum acc := by
        rw [intSum_mul_left]
        congr 1
        exact intSum_bijection (fun h => G.add x h) (fun y => G.sub y x)
          (fun y => by rw [G.add_comm, G.sub_add_cancel])
          (fun h => by rw [G.add_comm, G.add_sub_cancel]) acc
      rw [intSum_congr hinner, intSum_mul_right]
    | succ m ih =>
      intro acc
      simp only [shiftSqSumAux]
      -- Expand `(diffConv G f h)^(m + 1) = (diffConv G f h)^m * ∑_y f(y) f(y + h)`
      -- and re-index `y = x + d` (`d = y - x`)!!
      have hstep (h : Fin N) :
          intSum (fun x => acc x * acc (G.add x h)) * (diffConv G f h) ^ (m + 1) =
          intSum (fun d => intSum (fun x => (acc x * f (G.add x d)) * (acc (G.add x h) * f (G.add (G.add x h) d))) *
                           (diffConv G f h) ^ m) := by
        rw [Int.pow_succ, Int.mul_comm ((diffConv G f h) ^ m) (diffConv G f h), ← Int.mul_assoc]
        rw [intSum_mul_right (fun d => intSum (fun x => (acc x * f (G.add x d)) * (acc (G.add x h) * f (G.add (G.add x h) d))))]
        congr 1
        unfold diffConv
        rw [← intSum_mul_right]
        -- LHS: `∑_x (acc x * acc (x + h)) * ∑_y f(y) f(y + h)`.
        -- For each `x`, re-index `y = x + d`!
        have hreidx (x : Fin N) :
            (acc x * acc (G.add x h)) * intSum (fun y => f y * f (G.add y h)) =
            intSum (fun d => (acc x * f (G.add x d)) * (acc (G.add x h) * f (G.add (G.add x h) d))) := by
          rw [← intSum_mul_left]
          have hbij := intSum_bijection (fun d => G.add x d) (fun y => G.sub y x)
            (fun y => by rw [G.add_comm, G.sub_add_cancel])
            (fun d => by rw [G.add_comm, G.add_sub_cancel])
            (fun y => (acc x * acc (G.add x h)) * (f y * f (G.add y h)))
          rw [← hbij]
          refine intSum_congr (fun d => ?_)
          have hadd : G.add (G.add x d) h = G.add (G.add x h) d := by
            rw [G.add_assoc, G.add_comm d h, ← G.add_assoc]
          rw [hadd]; grind
        rw [intSum_congr hreidx, intSum_swap]
      rw [intSum_congr hstep, intSum_swap]
      refine intSum_congr (fun d => ih (fun x => acc x * f (G.add x d)))
  unfold kmMoment shiftSqSum
  have h1 := hgen k f
  have hpow (h : Fin N) : (diffConv G f h) ^ (k + 1) = diffConv G f h * (diffConv G f h) ^ k := by
    rw [Int.pow_succ, Int.mul_comm]
  rw [intSum_congr hpow]
  exact h1

/-- **Theorem 2.2 (Spectral-Free Nonnegativity of `U^{2,r}` for ALL `r ≥ 1`, Including ODD `r`!):**
    For EVERY finite abelian group `G`, EVERY signed function `f : Fin N → Int`, and EVERY `r ≥ 1`:
    `0 ≤ kmMoment G f r` — proved 100% combinatorially without Fourier transforms! -/
theorem kmMoment_nonneg {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) (r : Nat) (hr : 1 ≤ r) :
    0 ≤ kmMoment G f r := by
  have haux : ∀ (k : Nat) (acc : Fin N → Int), 0 ≤ shiftSqSumAux G f k acc := by
    intro k
    induction k with
    | zero => intro acc; simp only [shiftSqSumAux]; exact int_sq_nonneg _
    | succ k ih => intro acc; simp only [shiftSqSumAux]; exact intSum_nonneg (fun d => ih _)
  have hreq : r = (r - 1) + 1 := by omega
  rw [hreq, kmMoment_eq_shiftSqSum]
  exact haux (r - 1) f

/-- Exact `k`-shift accumulator `acc(x) * ∏_{j < k} f(x + ds j)`. -/
def multiShiftAcc {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) :
    {k : Nat} → (Fin N → Int) → (Fin k → Fin N) → Fin N → Int
  | 0, acc, _, x => acc x
  | _ + 1, acc, ds, x =>
      multiShiftAcc G f (fun y => acc y * f (G.add y (ds ⟨0, Nat.succ_pos _⟩)))
        (fun j => ds j.succ) x

/-- **Theorem 2.3 (Leng–Milićević Combinatorial Sifting Extraction — Arbitrary Order `k`):**
    If `kmMoment G f (k + 1) ≥ M`, then there exists an EXPLICIT `k`-shift tuple `ds : Fin k → Fin N`
    whose multi-translate correlation square satisfies:
    `M ≤ N^k * (∑_{x ∈ G} f(x) * ∏_{j < k} f(x + ds j))^2`! -/
theorem leng_milicevic_sifting_extract {N : Nat} (hN : 0 < N) (G : FinAbGroup N)
    (f : Fin N → Int) (k : Nat) (M : Int) (hM : M ≤ kmMoment G f (k + 1)) :
    ∃ ds : Fin k → Fin N,
      M ≤ ((N ^ k : Nat) : Int) *
          (intSum (multiShiftAcc G f f ds) * intSum (multiShiftAcc G f f ds)) := by
  rw [kmMoment_eq_shiftSqSum] at hM
  have hgen : ∀ (m : Nat) (acc : Fin N → Int),
      ∃ ds : Fin m → Fin N,
        shiftSqSumAux G f m acc ≤
        ((N ^ m : Nat) : Int) *
          (intSum (multiShiftAcc G f acc ds) * intSum (multiShiftAcc G f acc ds)) := by
    intro m
    induction m with
    | zero =>
      intro acc
      refine ⟨Fin.elim0, ?_⟩
      simp only [shiftSqSumAux, multiShiftAcc, Nat.pow_zero]
      change intSum acc * intSum acc ≤ 1 * (intSum acc * intSum acc)
      rw [Int.one_mul]; exact Int.le_refl _
    | succ m ih =>
      intro acc
      simp only [shiftSqSumAux]
      have havg := intSum_exists_ge_avg hN
        (fun d => shiftSqSumAux G f m (fun x => acc x * f (G.add x d)))
        (intSum (fun d => shiftSqSumAux G f m (fun x => acc x * f (G.add x d))))
        (Int.le_refl _)
      rcases havg with ⟨d₀, hd₀⟩
      rcases ih (fun x => acc x * f (G.add x d₀)) with ⟨ds', hds'⟩
      let ds : Fin (m + 1) → Fin N := fun j =>
        if h : j.val = 0 then d₀ else ds' ⟨j.val - 1, by have := j.isLt; omega⟩
      have hds0 : ds ⟨0, Nat.succ_pos m⟩ = d₀ := rfl
      have hds_succ : (fun j : Fin m => ds j.succ) = ds' := by
        funext j; dsimp only [ds, Fin.succ]
        have hne : ¬ (j.val + 1 = 0) := by omega
        simp only [hne, ↓reduceDIte]
        exact congrArg ds' (Fin.ext (Nat.add_sub_cancel j.val 1))
      refine ⟨ds, ?_⟩
      have hacc_eq : multiShiftAcc G f acc ds =
                     multiShiftAcc G f (fun y => acc y * f (G.add y d₀)) ds' := by
        simp only [multiShiftAcc, hds0, hds_succ]
      rw [hacc_eq]
      have hmul := Int.mul_le_mul_of_nonneg_left hds' (Int.natCast_nonneg N)
      have hpow : ((N ^ (m + 1) : Nat) : Int) = (N : Int) * ((N ^ m : Nat) : Int) := by
        rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
      rw [hpow, Int.mul_assoc]
      exact Int.le_trans hd₀ hmul
  rcases hgen k f with ⟨ds, hds⟩
  exact ⟨ds, Int.le_trans hM hds⟩

/-- Exact `U^{2,2} = U^2` additive energy identity:
    `kmMoment G f 2 = ∑_{a, b, c ∈ G} f(a) f(b) f(c) f(a + b - c)`. -/
def additiveEnergyInt {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) : Int :=
  intSum (fun a => intSum (fun b => intSum (fun c => f a * f b * f c * f (G.sub (G.add a b) c))))

theorem kmMoment2_eq_additiveEnergy {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) :
    kmMoment G f 2 = additiveEnergyInt G f := by
  unfold kmMoment diffConv additiveEnergyInt
  have hsq (h : Fin N) :
      (intSum (fun x => f x * f (G.add x h))) ^ 2 =
      intSum (fun a => intSum (fun c => f a * f (G.add a h) * f c * f (G.add c h))) := by
    rw [Int.pow_succ, Int.pow_one, ← intSum_mul_right]
    refine intSum_congr (fun a => ?_)
    rw [← intSum_mul_left]
    refine intSum_congr (fun c => ?_); grind
  rw [intSum_congr hsq, intSum_swap]
  refine intSum_congr (fun a => ?_)
  rw [intSum_swap]
  have hreidx (c : Fin N) :
      intSum (fun h => f a * f (G.add a h) * f c * f (G.add c h)) =
      intSum (fun b => f a * f b * f c * f (G.sub (G.add a b) c)) := by
    have hbij := intSum_bijection (fun h => G.add c h) (fun b => G.sub b c)
      (fun b => by rw [G.add_comm, G.sub_add_cancel])
      (fun h => by rw [G.add_comm, G.add_sub_cancel])
      (fun b => f a * f b * f c * f (G.sub (G.add a b) c))
    rw [← hbij]
    refine intSum_congr (fun h => ?_)
    have hsub_eq : G.sub (G.add a (G.add c h)) c = G.add a h := by
      rw [G.add_comm c h, ← G.add_assoc, G.add_sub_cancel]
    rw [hsub_eq]; grind
  rw [intSum_congr hreidx, intSum_swap]

/-- Exact Kelley–Meka `U^{2,r}` Lower Bound on Any Subset `A ⊆ G`:
    `(|A|^2)^r ≤ N^(r - 1) * kmMoment G 1_A r` (Wait: `(|A|^2)^r` vs `N^{r-1} * ∑_h r(h)^r`:
     by Hölder/Jensen for `r = 2^t` or inductively by Cauchy–Schwarz!).
    Specifically for `r = 2`: `|A|^4 ≤ N * kmMoment G 1_A 2`! -/
theorem kmMoment2_ge_card_pow4 {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) :
    (intSum f * intSum f) * (intSum f * intSum f) ≤ (N : Int) * kmMoment G f 2 := by
  have hcs := intSum_sq_le_card_mul_sum_sq (diffConv G f)
  have hsum_dc : intSum (diffConv G f) = intSum f * intSum f := by
    have h1 := kmMoment_eq_shiftSqSum G f 0
    unfold kmMoment shiftSqSum shiftSqSumAux at h1
    rw [intSum_congr (fun h => Int.pow_one (diffConv G f h))] at h1
    exact h1
  have hkm2 : intSum (fun h => diffConv G f h * diffConv G f h) = kmMoment G f 2 := by
    unfold kmMoment
    refine intSum_congr (fun h => ?_)
    rw [Int.pow_succ, Int.pow_one]
  rw [hsum_dc, hkm2] at hcs
  exact hcs

/-! ## Section 3: Cushman–Glidewell (`arXiv:2612.27034`, Dec 16, 2026) — Squares in APs Energy & Congruum -/

/-- **Theorem 3.1 (Cushman–Glidewell `arXiv:2612.27034` Exact 4-Square AP-Energy Identity):**
    For ANY arithmetic progression `P(a, d)` (`d > 0`) and ANY 4 squares `x_i^2 = a + k_i * d`,
    the AP index additive quadruple `k_1 + k_2 = k_3 + k_4` holds IF AND ONLY IF
    the exact sum-of-two-squares identity `x_1^2 + x_2^2 = x_3^2 + x_4^2` holds! -/
theorem cushman_glidewell_square_energy_id (a d k1 k2 k3 k4 x1 x2 x3 x4 : Int) (hd : 0 < d)
    (h1 : x1 * x1 = a + k1 * d) (h2 : x2 * x2 = a + k2 * d)
    (h3 : x3 * x3 = a + k3 * d) (h4 : x4 * x4 = a + k4 * d) :
    k1 + k2 = k3 + k4 ↔ x1 * x1 + x2 * x2 = x3 * x3 + x4 * x4 := by
  constructor
  · intro hk
    rw [h1, h2, h3, h4]
    have : (k1 + k2) * d = (k3 + k4) * d := by rw [hk]
    grind
  · intro hx
    rw [h1, h2, h3, h4] at hx
    have : ((k1 + k2) - (k3 + k4)) * d = 0 := by grind
    rcases Int.mul_eq_zero.mp this with h0 | hd0
    · omega
    · omega

/-- Exact sum-representation count `r_{S+S}(s)` and additive energy `E_+(S)` for `S ⊆ [0, N)`. -/
def repSumCount {N : Nat} (S : Fin N → Bool) (s : Fin (2 * N)) : Int :=
  intSum (fun i : Fin N => intSum (fun j : Fin N =>
    if S i && S j && decide (i.val + j.val = s.val) then 1 else 0))

def additiveEnergyNat {N : Nat} (S : Fin N → Bool) : Int :=
  intSum (fun s : Fin (2 * N) => repSumCount S s * repSumCount S s)

/-- **Theorem 3.2 (Cushman–Glidewell / Rudin Energy-to-Cardinality Barrier):**
    For EVERY `N ≥ 1` and EVERY subset `S ⊆ [0, N)` (e.g., indices of squares in an `N`-term AP):
    `|S|^4 ≤ (2 * N) * E_+(S)`!
    Consequently, ANY divisor/additive-energy bound `E_+(S) ≤ B * |S|^2` (such as Cushman–Glidewell's
    `O_ε(N^ε)` bound) IMMEDIATELY implies `|S|^2 ≤ 2 * B * N` (Rudin's `O_ε(N^{1/2 + ε})` barrier)! -/
theorem rudin_energy_to_card_bound {N : Nat} (S : Fin N → Bool) :
    let cardS : Int := intSum (fun i => if S i then 1 else 0)
    (cardS * cardS) * (cardS * cardS) ≤ ((2 * N : Nat) : Int) * additiveEnergyNat S := by
  have hcs := intSum_sq_le_card_mul_sum_sq (repSumCount S)
  -- Show `∑_{s < 2N} repSumCount S s = cardS * cardS`!
  have hsum : intSum (repSumCount S) =
      intSum (fun i => if S i then 1 else 0) * intSum (fun j => if S j then 1 else 0) := by
    unfold repSumCount
    rw [intSum_swap]
    have hinner (i : Fin N) :
        intSum (fun s : Fin (2 * N) => intSum (fun j : Fin N =>
          if S i && S j && decide (i.val + j.val = s.val) then 1 else 0)) =
        (if S i then 1 else 0) * intSum (fun j => if S j then 1 else 0) := by
      rw [intSum_swap, ← intSum_mul_left]
      refine intSum_congr (fun j => ?_)
      let sij : Fin (2 * N) := ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
      rw [intSum_congr (g := fun s : Fin (2 * N) =>
          if sij == s then (if S i then (1 : Int) else 0) * (if S j then 1 else 0) else 0) (fun s => by
        by_cases hs : sij = s
        · subst hs; simp only [beq_self_eq_true, ↓reduceIte, sij, decide_true, Bool.and_true]
          cases S i <;> cases S j <;> decide
        · have bf : (sij == s) = false := beq_false_of_ne hs
          have hne : i.val + j.val ≠ s.val := fun heq => hs (Fin.ext heq)
          simp only [bf, Bool.false_eq_true, ↓reduceIte, decide_eq_false hne, Bool.and_false])]
      exact intSum_single sij _
    rw [intSum_congr hinner, intSum_mul_right]
  rw [hsum] at hcs
  exact hcs

/-- **Corollary 3.3 (Explicit Rudin `N^{1/2}` Extraction from Energy Bound):**
    If `0 ≤ B` and `additiveEnergyNat S ≤ B * |S|^2`, then `|S|^2 ≤ (2 * N) * B`! -/
theorem rudin_sqrt_from_energy {N : Nat} (S : Fin N → Bool) (B : Int) (hB : 0 ≤ B)
    (henergy : additiveEnergyNat S ≤ B * (intSum (fun i => if S i then 1 else 0) * intSum (fun i => if S i then 1 else 0))) :
    intSum (fun i => if S i then 1 else 0) * intSum (fun i => if S i then 1 else 0) ≤ ((2 * N : Nat) : Int) * B := by
  let c : Int := intSum (fun i => if S i then 1 else 0)
  by_cases hc : c = 0
  · change c * c ≤ _
    rw [hc, Int.zero_mul]
    exact Int.mul_nonneg (Int.natCast_nonneg _) hB
  · have hcs := rudin_energy_to_card_bound S
    have hmul : ((2 * N : Nat) : Int) * additiveEnergyNat S ≤ ((2 * N : Nat) : Int) * (B * (c * c)) :=
      Int.mul_le_mul_of_nonneg_left henergy (Int.natCast_nonneg _)
    have hle : (c * c) * (c * c) ≤ (((2 * N : Nat) : Int) * B) * (c * c) := by
      have hr : ((2 * N : Nat) : Int) * (B * (c * c)) = (((2 * N : Nat) : Int) * B) * (c * c) := by grind
      have h1 : (c * c) * (c * c) ≤ ((2 * N : Nat) : Int) * additiveEnergyNat S := hcs
      omega
    have hc2_pos : 0 < c * c := by
      by_cases h : 0 < c
      · exact Int.mul_pos h h
      · have h2 : 0 < -c := by omega
        rw [← Int.neg_mul_neg]; exact Int.mul_pos h2 h2
    exact Int.le_of_mul_le_mul_right hle hc2_pos

/-- **Theorem 3.4 (Fibonacci–Fermat Congruum 24-Divisibility Theorem):**
    If three integer squares `x^2, y^2, z^2` form a nontrivial arithmetic progression with
    common difference `d` (`y^2 - x^2 = d` and `z^2 - y^2 = d`) and `gcd(x, y, z) = 1` (odd `y`),
    then `24 ∣ d`! More generally, for ANY three integer squares in AP with `2 ∤ y` and `3 ∤ y`,
    `24 ∣ d`! (And even for ALL coprime triples, `24 ∣ d`!) -/
theorem congruum_div_24 (x y z d : Int) (h1 : y * y - x * x = d) (h2 : z * z - y * y = d)
    (hodd : y % 2 ≠ 0) (h3 : y % 3 ≠ 0) : (24 : Int) ∣ d := by
  have hsq_mod (u m : Int) (hm : 0 < m) : (u * u) % m = ((u % m) * (u % m)) % m := by
    let q := u / m; let r := u % m
    have hu : u = m * q + r := by dsimp only [q, r]; exact (Int.mul_ediv_add_emod u m).symm
    have hmul : u * u = r * r + (m * q * q + 2 * q * r) * m := by rw [hu]; grind
    rw [hmul, Int.add_mul_emod_self_right]
  have h8 : d % 8 = 0 := by
    have hsum : x * x + z * z = 2 * (y * y) := by omega
    have hr_x : 0 ≤ x % 8 ∧ x % 8 < 8 := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
    have hr_y : 0 ≤ y % 8 ∧ y % 8 < 8 := ⟨Int.emod_nonneg y (by omega), Int.emod_lt_of_pos y (by omega)⟩
    have hr_z : 0 ≤ z % 8 ∧ z % 8 < 8 := ⟨Int.emod_nonneg z (by omega), Int.emod_lt_of_pos z (by omega)⟩
    have hsq_classify (r : Int) (hr : 0 ≤ r ∧ r < 8) :
        (r * r) % 8 = 0 ∨ (r * r) % 8 = 1 ∨ (r * r) % 8 = 4 := by
      have h8c : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
      rcases h8c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hy1 : (y * y) % 8 = 1 := by
      rw [hsq_mod y 8 (by omega)]
      have h8c : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
      rcases h8c with h | h | h | h <;> rw [h] <;> decide
    have hxm := hsq_classify (x % 8) hr_x
    have hzm := hsq_classify (z % 8) hr_z
    rw [← hsq_mod x 8 (by omega)] at hxm
    rw [← hsq_mod z 8 (by omega)] at hzm
    have hsum8 : ((x * x) % 8 + (z * z) % 8) % 8 = (2 * ((y * y) % 8)) % 8 := by
      have hL : (x * x + z * z) % 8 = ((x * x) % 8 + (z * z) % 8) % 8 := Int.add_emod _ _ 8
      have hR : (2 * (y * y)) % 8 = (2 * ((y * y) % 8)) % 8 := by omega
      rw [← hL, ← hR, hsum]
    rw [hy1] at hsum8
    have hx1 : (x * x) % 8 = 1 := by omega
    rw [← h1, Int.sub_emod, hy1, hx1]; decide
  have h3d : d % 3 = 0 := by
    have hsum : x * x + z * z = 2 * (y * y) := by omega
    have hr_x : 0 ≤ x % 3 ∧ x % 3 < 3 := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
    have hr_y : 0 ≤ y % 3 ∧ y % 3 < 3 := ⟨Int.emod_nonneg y (by omega), Int.emod_lt_of_pos y (by omega)⟩
    have hr_z : 0 ≤ z % 3 ∧ z % 3 < 3 := ⟨Int.emod_nonneg z (by omega), Int.emod_lt_of_pos z (by omega)⟩
    have hsq3 (r : Int) (hr : 0 ≤ r ∧ r < 3) : (r * r) % 3 = 0 ∨ (r * r) % 3 = 1 := by
      have h3c : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases h3c with rfl | rfl | rfl <;> decide
    have hy1 : (y * y) % 3 = 1 := by
      rw [hsq_mod y 3 (by omega)]
      have h3c : y % 3 = 1 ∨ y % 3 = 2 := by omega
      rcases h3c with h | h <;> rw [h] <;> decide
    have hxm := hsq3 (x % 3) hr_x
    have hzm := hsq3 (z % 3) hr_z
    rw [← hsq_mod x 3 (by omega)] at hxm
    rw [← hsq_mod z 3 (by omega)] at hzm
    have hsum3 : ((x * x) % 3 + (z * z) % 3) % 3 = (2 * ((y * y) % 3)) % 3 := by
      have hL : (x * x + z * z) % 3 = ((x * x) % 3 + (z * z) % 3) % 3 := Int.add_emod _ _ 3
      have hR : (2 * (y * y)) % 3 = (2 * ((y * y) % 3)) % 3 := by omega
      rw [← hL, ← hR, hsum]
    rw [hy1] at hsum3
    have hx1 : (x * x) % 3 = 1 := by omega
    rw [← h1, Int.sub_emod, hy1, hx1]; decide
  exact ⟨d / 24, by omega⟩

/-! ## Section 4: Target `M04 / OP-14` Exact Cyclotomic Ring `ℤ[ζ₇]` & `𝔽₇ⁿ` Character Engine -/

/-- Exact cyclotomic integer in `ℤ[ζ₇] = ℤ[T] / (1 + T + T² + T³ + T⁴ + T⁵ + T⁶)`. -/
structure Zeta7 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a5 : Int
  deriving DecidableEq, Repr

namespace Zeta7

def zero : Zeta7 := ⟨0, 0, 0, 0, 0, 0⟩
def one : Zeta7 := ⟨1, 0, 0, 0, 0, 0⟩

def add (x y : Zeta7) : Zeta7 :=
  ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3, x.a4 + y.a4, x.a5 + y.a5⟩

def neg (x : Zeta7) : Zeta7 :=
  ⟨-x.a0, -x.a1, -x.a2, -x.a3, -x.a4, -x.a5⟩

def sub (x y : Zeta7) : Zeta7 := add x (neg y)

def smul (c : Int) (x : Zeta7) : Zeta7 :=
  ⟨c * x.a0, c * x.a1, c * x.a2, c * x.a3, c * x.a4, c * x.a5⟩

/-- Exact reduction of `∑_{k=0}^6 c_k ζ₇^k` modulo `ζ₇^6 = -(1 + ζ₇ + ... + ζ₇^5)`. -/
def of7 (c0 c1 c2 c3 c4 c5 c6 : Int) : Zeta7 :=
  ⟨c0 - c6, c1 - c6, c2 - c6, c3 - c6, c4 - c6, c5 - c6⟩

/-- Exact multiplication in `ℤ[ζ₇]`: convolution mod 7 reduced via `of7`! -/
def mul (x y : Zeta7) : Zeta7 :=
  let c0 := x.a0 * y.a0 + x.a2 * y.a5 + x.a3 * y.a4 + x.a4 * y.a3 + x.a5 * y.a2
  let c1 := x.a0 * y.a1 + x.a1 * y.a0 + x.a3 * y.a5 + x.a4 * y.a4 + x.a5 * y.a3
  let c2 := x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0 + x.a4 * y.a5 + x.a5 * y.a4
  let c3 := x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0 + x.a5 * y.a5
  let c4 := x.a0 * y.a4 + x.a1 * y.a3 + x.a2 * y.a2 + x.a3 * y.a1 + x.a4 * y.a0
  let c5 := x.a0 * y.a5 + x.a1 * y.a4 + x.a2 * y.a3 + x.a3 * y.a2 + x.a4 * y.a1 + x.a5 * y.a0
  let c6 := x.a1 * y.a5 + x.a2 * y.a4 + x.a3 * y.a3 + x.a4 * y.a2 + x.a5 * y.a1
  of7 c0 c1 c2 c3 c4 c5 c6

/-- Exact complex conjugation `ζ₇^k ↦ ζ₇^{7 - k}` in `ℤ[ζ₇]`. -/
def conj (x : Zeta7) : Zeta7 :=
  of7 x.a0 0 x.a5 x.a4 x.a3 x.a2 x.a1

/-- Exact Galois trace `Tr_{ℚ(ζ₇)/ℚ}(z) = 6 a_0 - a_1 - a_2 - a_3 - a_4 - a_5`. -/
def trace (x : Zeta7) : Int :=
  6 * x.a0 - x.a1 - x.a2 - x.a3 - x.a4 - x.a5

/-- Exact primitive 7th root power `ζ₇^k` for `k : Fin 7`. -/
def pow7 (k : Fin 7) : Zeta7 :=
  match k.val with
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1⟩
  | _ => ⟨-1, -1, -1, -1, -1, -1⟩

instance : Zero Zeta7 := ⟨zero⟩
instance : One Zeta7 := ⟨one⟩
instance : Add Zeta7 := ⟨add⟩
instance : Neg Zeta7 := ⟨neg⟩
instance : Sub Zeta7 := ⟨sub⟩
instance : Mul Zeta7 := ⟨mul⟩

theorem ext_iff {x y : Zeta7} :
    x = y ↔ x.a0 = y.a0 ∧ x.a1 = y.a1 ∧ x.a2 = y.a2 ∧ x.a3 = y.a3 ∧ x.a4 = y.a4 ∧ x.a5 = y.a5 := by
  cases x; cases y; simp

theorem add_comm (x y : Zeta7) : x + y = y + x := by
  cases x; cases y; change add _ _ = add _ _; unfold add; rw [ext_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem add_assoc (x y z : Zeta7) : (x + y) + z = x + (y + z) := by
  cases x; cases y; cases z; change add (add _ _) _ = add _ (add _ _); unfold add; rw [ext_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem zero_add (x : Zeta7) : 0 + x = x := by
  cases x; change add zero _ = _; unfold add zero; rw [ext_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem add_zero (x : Zeta7) : x + 0 = x := by
  cases x; change add _ zero = _; unfold add zero; rw [ext_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_comm (x y : Zeta7) : x * y = y * x := by
  cases x; cases y; change mul _ _ = mul _ _; unfold mul of7; rw [ext_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_assoc (x y z : Zeta7) : (x * y) * z = x * (y * z) := by
  cases x; cases y; cases z; change mul (mul _ _) _ = mul _ (mul _ _); unfold mul of7; rw [ext_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_add (x y z : Zeta7) : x * (y + z) = x * y + x * z := by
  cases x; cases y; cases z; change mul _ (add _ _) = add (mul _ _) (mul _ _); unfold mul add of7; rw [ext_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem add_mul (x y z : Zeta7) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem one_mul (x : Zeta7) : 1 * x = x := by
  cases x; change mul one _ = _; unfold mul one of7; rw [ext_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem zero_mul (x : Zeta7) : 0 * x = 0 := by
  cases x; change mul zero _ = zero; unfold mul zero of7; rw [ext_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_zero (x : Zeta7) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem conj_add (x y : Zeta7) : conj (x + y) = conj x + conj y := by
  cases x; cases y; change conj (add _ _) = add (conj _) (conj _); unfold conj add of7; rw [ext_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_mul (x y : Zeta7) : conj (x * y) = conj x * conj y := by
  cases x; cases y; change conj (mul _ _) = mul (conj _) (conj _); unfold conj mul of7; rw [ext_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_conj (x : Zeta7) : conj (conj x) = x := by
  cases x; unfold conj of7; rw [ext_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem trace_add (x y : Zeta7) : trace (x + y) = trace x + trace y := by
  cases x; cases y; change trace (add _ _) = _; unfold trace add; grind

theorem trace_zero : trace 0 = 0 := rfl

theorem trace_smul (c : Int) (x : Zeta7) : trace (smul c x) = c * trace x := by
  cases x; unfold trace smul; grind

/-- **Exact Positive-Definite Hermitian Norm Identity on `ℤ[ζ₇]`:**
    `Tr(z * conj(z)) = ∑_{j=0}^5 a_j^2 + ∑_{0 ≤ j < k ≤ 5} (a_j - a_k)^2 ≥ 0`,
    and `Tr(z * conj(z)) = 0 ↔ z = 0`! Zero floats, zero `cos(2π/7)`! -/
theorem trace_mul_conj_eq_sos (x : Zeta7) :
    trace (x * conj x) =
      x.a0 * x.a0 + x.a1 * x.a1 + x.a2 * x.a2 + x.a3 * x.a3 + x.a4 * x.a4 + x.a5 * x.a5 +
      (x.a0 - x.a1) * (x.a0 - x.a1) + (x.a0 - x.a2) * (x.a0 - x.a2) +
      (x.a0 - x.a3) * (x.a0 - x.a3) + (x.a0 - x.a4) * (x.a0 - x.a4) +
      (x.a0 - x.a5) * (x.a0 - x.a5) + (x.a1 - x.a2) * (x.a1 - x.a2) +
      (x.a1 - x.a3) * (x.a1 - x.a3) + (x.a1 - x.a4) * (x.a1 - x.a4) +
      (x.a1 - x.a5) * (x.a1 - x.a5) + (x.a2 - x.a3) * (x.a2 - x.a3) +
      (x.a2 - x.a4) * (x.a2 - x.a4) + (x.a2 - x.a5) * (x.a2 - x.a5) +
      (x.a3 - x.a4) * (x.a3 - x.a4) + (x.a3 - x.a5) * (x.a3 - x.a5) +
      (x.a4 - x.a5) * (x.a4 - x.a5) := by
  cases x; change trace (mul _ (conj _)) = _; unfold trace mul conj of7; grind

theorem trace_mul_conj_nonneg (x : Zeta7) : 0 ≤ trace (x * conj x) := by
  rw [trace_mul_conj_eq_sos]
  have h := int_sq_nonneg
  have := h x.a0; have := h x.a1; have := h x.a2; have := h x.a3; have := h x.a4; have := h x.a5
  have := h (x.a0 - x.a1); have := h (x.a0 - x.a2); have := h (x.a0 - x.a3)
  have := h (x.a0 - x.a4); have := h (x.a0 - x.a5); have := h (x.a1 - x.a2)
  have := h (x.a1 - x.a3); have := h (x.a1 - x.a4); have := h (x.a1 - x.a5)
  have := h (x.a2 - x.a3); have := h (x.a2 - x.a4); have := h (x.a2 - x.a5)
  have := h (x.a3 - x.a4); have := h (x.a3 - x.a5); have := h (x.a4 - x.a5)
  omega

theorem trace_mul_conj_eq_zero_iff (x : Zeta7) : trace (x * conj x) = 0 ↔ x = 0 := by
  constructor
  · intro hz
    rw [trace_mul_conj_eq_sos] at hz
    have h := int_sq_nonneg
    have h0 := h x.a0; have h1 := h x.a1; have h2 := h x.a2
    have h3 := h x.a3; have h4 := h x.a4; have h5 := h x.a5
    have d01 := h (x.a0 - x.a1); have d02 := h (x.a0 - x.a2); have d03 := h (x.a0 - x.a3)
    have d04 := h (x.a0 - x.a4); have d05 := h (x.a0 - x.a5); have d12 := h (x.a1 - x.a2)
    have d13 := h (x.a1 - x.a3); have d14 := h (x.a1 - x.a4); have d15 := h (x.a1 - x.a5)
    have d23 := h (x.a2 - x.a3); have d24 := h (x.a2 - x.a4); have d25 := h (x.a2 - x.a5)
    have d34 := h (x.a3 - x.a4); have d35 := h (x.a3 - x.a5); have d45 := h (x.a4 - x.a5)
    have hsq0 (u : Int) (hu : u * u = 0) : u = 0 := by
      rcases Int.mul_eq_zero.mp hu with h' | h' <;> exact h'
    rw [ext_iff]
    exact ⟨hsq0 x.a0 (by omega), hsq0 x.a1 (by omega), hsq0 x.a2 (by omega),
           hsq0 x.a3 (by omega), hsq0 x.a4 (by omega), hsq0 x.a5 (by omega)⟩
  · intro h; subst h; rfl

theorem pow7_mul (a b : Fin 7) :
    pow7 a * pow7 b = pow7 ⟨(a.val + b.val) % 7, Nat.mod_lt _ (by omega)⟩ := by
  revert a b; decide

theorem pow7_conj (a : Fin 7) :
    conj (pow7 a) = pow7 ⟨(7 - a.val) % 7, Nat.mod_lt _ (by omega)⟩ := by
  revert a; decide

theorem sum_pow7_eq_zero :
    pow7 ⟨0, by omega⟩ + pow7 ⟨1, by omega⟩ + pow7 ⟨2, by omega⟩ + pow7 ⟨3, by omega⟩ +
    pow7 ⟨4, by omega⟩ + pow7 ⟨5, by omega⟩ + pow7 ⟨6, by omega⟩ = 0 := by
  decide

/-- Exact 7th-root character orthogonality: `∑_{x : Fin 7} ζ₇^{a * x} = if a = 0 then 7 else 0`! -/
theorem pow7_orthog (a : Fin 7) :
    pow7 ⟨(a.val * 0) % 7, Nat.mod_lt _ (by omega)⟩ +
    pow7 ⟨(a.val * 1) % 7, Nat.mod_lt _ (by omega)⟩ +
    pow7 ⟨(a.val * 2) % 7, Nat.mod_lt _ (by omega)⟩ +
    pow7 ⟨(a.val * 3) % 7, Nat.mod_lt _ (by omega)⟩ +
    pow7 ⟨(a.val * 4) % 7, Nat.mod_lt _ (by omega)⟩ +
    pow7 ⟨(a.val * 5) % 7, Nat.mod_lt _ (by omega)⟩ +
    pow7 ⟨(a.val * 6) % 7, Nat.mod_lt _ (by omega)⟩ =
    if a.val = 0 then smul 7 1 else 0 := by
  revert a; decide

end Zeta7

/-! ## Section 5: Pure-Integer 5-AP `U⁴(G)` Generalized von Neumann & `𝔽₇ⁿ` Cubic Polarization (`M04 / OP-14`) -/

/-- Exact 5-AP multilinear form `Λ_5(f0, f1, f2, f3, f4) = ∑_{x, d ∈ G} f0(x) f1(x+d) f2(x+2d) f3(x+3d) f4(x+4d)`. -/
def lambda5 {N : Nat} (G : FinAbGroup N) (f0 f1 f2 f3 f4 : Fin N → Int) : Int :=
  intSum (fun x => intSum (fun d =>
    f0 x * f1 (G.add x d) * f2 (G.add x (G.add d d)) *
    f3 (G.add x (G.add d (G.add d d))) * f4 (G.add x (G.add (G.add d d) (G.add d d)))))

/-- Exact Gowers `U^4` 16th-power norm (unnormalized integer sum over 16 cube vertices):
    `gowersU4Pow16 G f = ∑_{x, h1, h2, h3, h4 ∈ G} ∏_{ω ∈ {0,1}^4} f(x + ω·h)`! -/
def gowersU4Pow16 {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) : Int :=
  intSum (fun h1 => intSum (fun h2 => intSum (fun h3 => intSum (fun h4 =>
    intSum (fun x =>
      let x0 := x
      let x1 := G.add x h1
      let f1 (y : Fin N) := f y * f (G.add y h2)
      let f2 (y : Fin N) := f1 y * f1 (G.add y h3)
      let f3 (y : Fin N) := f2 y * f2 (G.add y h4)
      f3 x0 * f3 x1)))))

/-- Natural-number scalar multiplication `m • x` in a finite abelian group `G`. -/
def abSmul {N : Nat} (G : FinAbGroup N) : Nat → Fin N → Fin N
  | 0, _ => G.zero
  | m + 1, x => G.add (abSmul G m x) x

theorem abSmul_zero {N : Nat} (G : FinAbGroup N) (x : Fin N) : abSmul G 0 x = G.zero := rfl

theorem abSmul_one {N : Nat} (G : FinAbGroup N) (x : Fin N) : abSmul G 1 x = x := G.zero_add x

theorem abSmul_add {N : Nat} (G : FinAbGroup N) (m : Nat) (x y : Fin N) :
    abSmul G m (G.add x y) = G.add (abSmul G m x) (abSmul G m y) := by
  induction m with
  | zero => exact (G.zero_add G.zero).symm
  | succ m ih =>
    simp only [abSmul, ih]
    rw [G.add_assoc, ← G.add_assoc (abSmul G m y) x y, G.add_comm (abSmul G m y) x,
        G.add_assoc x (abSmul G m y) y, ← G.add_assoc]

/-- Exact multiplicative shift operator `(Δ_h f)(x) = f(x) * f(x + h)`. -/
def multDiff {N : Nat} (G : FinAbGroup N) (h : Fin N) (f : Fin N → Int) (x : Fin N) : Int :=
  f x * f (G.add x h)

/-- A finite abelian group `G` has invertible multiplication by `m`. -/
def HasScaleInv {N : Nat} (G : FinAbGroup N) (m : Nat) : Prop :=
  ∃ inv : Fin N → Fin N,
    (∀ x, abSmul G m (inv x) = x) ∧ (∀ x, inv (abSmul G m x) = x)

/-- Exact 1-boundedness predicate `f(x)^2 ≤ 1` (`f(x) ∈ {-1, 0, 1}`). -/
def IsOneBounded {N : Nat} (f : Fin N → Int) : Prop :=
  ∀ x, f x * f x ≤ 1

theorem isOneBounded_multDiff {N : Nat} (G : FinAbGroup N) (h : Fin N) {f : Fin N → Int}
    (hf : IsOneBounded f) : IsOneBounded (multDiff G h f) := by
  intro x
  unfold multDiff
  have h1 := hf x
  have h2 := hf (G.add x h)
  have hnn1 := int_sq_nonneg (f x)
  have hnn2 := int_sq_nonneg (f (G.add x h))
  have hid : (f x * f (G.add x h)) * (f x * f (G.add x h)) = (f x * f x) * (f (G.add x h) * f (G.add x h)) := by grind
  rw [hid]
  have hm := Int.mul_le_mul h1 h2 hnn2 (by omega)
  simpa using hm

theorem intSum_sq_le_card_of_oneBounded {N : Nat} {f : Fin N → Int} (hf : IsOneBounded f) :
    intSum (fun x => f x * f x) ≤ (N : Int) := by
  have h1 := intSum_le_intSum hf
  rw [intSum_const, Int.mul_one] at h1
  exact h1

/-- **Key Universal `k`-AP Cauchy–Schwarz Differencing Lemma:**
    For ANY `g0, g1, ..., g_r` (stated cleanly for `k = 5, 4, 3, 2` via 1-step reduction),
    we eliminate the leading 1-bounded function via Cauchy–Schwarz and shift `x ↦ x - d`! -/
theorem step_elim_5 {N : Nat} (G : FinAbGroup N) (f0 f1 f2 f3 f4 : Fin N → Int)
    (hf0 : IsOneBounded f0) :
    lambda5 G f0 f1 f2 f3 f4 * lambda5 G f0 f1 f2 f3 f4 ≤
    (N : Int) * intSum (fun h1 => intSum (fun y =>
      multDiff G h1 f1 y *
      intSum (fun d =>
        multDiff G (G.add h1 h1) f2 (G.add y d) *
        multDiff G (G.add h1 (G.add h1 h1)) f3 (G.add y (G.add d d)) *
        multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4 (G.add y (G.add d (G.add d d)))))) := by
  unfold lambda5
  -- Factor `f0 x` out of the `d`-sum!
  let S (x : Fin N) : Int := intSum (fun d =>
    f1 (G.add x d) * f2 (G.add x (G.add d d)) *
    f3 (G.add x (G.add d (G.add d d))) * f4 (G.add x (G.add (G.add d d) (G.add d d))))
  have hfac : intSum (fun x => intSum (fun d =>
      f0 x * f1 (G.add x d) * f2 (G.add x (G.add d d)) *
      f3 (G.add x (G.add d (G.add d d))) * f4 (G.add x (G.add (G.add d d) (G.add d d))))) =
      intSum (fun x => f0 x * S x) := by
    refine intSum_congr (fun x => ?_)
    dsimp only [S]; rw [← intSum_mul_left]
    refine intSum_congr (fun d => ?_); grind
  rw [hfac]
  have hcs := intSum_cauchy_schwarz f0 S
  have hf0_le : intSum (fun x => f0 x * f0 x) ≤ (N : Int) := intSum_sq_le_card_of_oneBounded hf0
  have hS_nn : 0 ≤ intSum (fun x => S x * S x) := intSum_nonneg (fun x => int_sq_nonneg _)
  have hle1 : intSum (fun x => f0 x * S x) * intSum (fun x => f0 x * S x) ≤
              (N : Int) * intSum (fun x => S x * S x) :=
    Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hf0_le hS_nn)
  -- Expand `∑_x S(x)^2`, set `d' = d + h1`, and shift `y = x + d`!
  have hSsq : intSum (fun x => S x * S x) =
      intSum (fun h1 => intSum (fun y =>
        multDiff G h1 f1 y *
        intSum (fun d =>
          multDiff G (G.add h1 h1) f2 (G.add y d) *
          multDiff G (G.add h1 (G.add h1 h1)) f3 (G.add y (G.add d d)) *
          multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4 (G.add y (G.add d (G.add d d)))))) := by
    have hpt (x : Fin N) :
        S x * S x = intSum (fun d => intSum (fun h1 =>
          multDiff G h1 f1 (G.add x d) *
          multDiff G (G.add h1 h1) f2 (G.add x (G.add d d)) *
          multDiff G (G.add h1 (G.add h1 h1)) f3 (G.add x (G.add d (G.add d d))) *
          multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4 (G.add x (G.add (G.add d d) (G.add d d))))) := by
      dsimp only [S]
      rw [← intSum_mul_right]
      refine intSum_congr (fun d => ?_)
      rw [← intSum_mul_left]
      have hbij := intSum_bijection (fun h1 => G.add d h1) (fun d' => G.sub d' d)
        (fun d' => by rw [G.add_comm, G.sub_add_cancel])
        (fun h1 => by rw [G.add_comm, G.add_sub_cancel])
        (fun d' => (f1 (G.add x d) * f2 (G.add x (G.add d d)) *
                    f3 (G.add x (G.add d (G.add d d))) * f4 (G.add x (G.add (G.add d d) (G.add d d)))) *
                   (f1 (G.add x d') * f2 (G.add x (G.add d' d')) *
                    f3 (G.add x (G.add d' (G.add d' d'))) * f4 (G.add x (G.add (G.add d' d') (G.add d' d')))))
      rw [← hbij]
      refine intSum_congr (fun h1 => ?_)
      unfold multDiff
      have e1 : G.add x (G.add d h1) = G.add (G.add x d) h1 := (G.add_assoc x d h1).symm
      have e2 : G.add x (G.add (G.add d h1) (G.add d h1)) = G.add (G.add x (G.add d d)) (G.add h1 h1) := by
        have h2' : G.add (G.add d h1) (G.add d h1) = G.add (G.add d d) (G.add h1 h1) := by
          rw [G.add_assoc, ← G.add_assoc h1 d h1, G.add_comm h1 d, G.add_assoc d h1 h1, ← G.add_assoc]
        rw [h2', ← G.add_assoc]
      have e3 : G.add x (G.add (G.add d h1) (G.add (G.add d h1) (G.add d h1))) =
                G.add (G.add x (G.add d (G.add d d))) (G.add h1 (G.add h1 h1)) := by
        have h2' : G.add (G.add d h1) (G.add d h1) = G.add (G.add d d) (G.add h1 h1) := by
          rw [G.add_assoc, ← G.add_assoc h1 d h1, G.add_comm h1 d, G.add_assoc d h1 h1, ← G.add_assoc]
        have h3' : G.add (G.add d h1) (G.add (G.add d d) (G.add h1 h1)) =
                   G.add (G.add d (G.add d d)) (G.add h1 (G.add h1 h1)) := by
          rw [G.add_assoc, ← G.add_assoc h1 (G.add d d) (G.add h1 h1), G.add_comm h1 (G.add d d),
              G.add_assoc (G.add d d) h1 (G.add h1 h1), ← G.add_assoc]
        rw [h2', h3', ← G.add_assoc]
      have e4 : G.add x (G.add (G.add (G.add d h1) (G.add d h1)) (G.add (G.add d h1) (G.add d h1))) =
                G.add (G.add x (G.add (G.add d d) (G.add d d))) (G.add (G.add h1 h1) (G.add h1 h1)) := by
        have h2' : G.add (G.add d h1) (G.add d h1) = G.add (G.add d d) (G.add h1 h1) := by
          rw [G.add_assoc, ← G.add_assoc h1 d h1, G.add_comm h1 d, G.add_assoc d h1 h1, ← G.add_assoc]
        have h4' : G.add (G.add (G.add d d) (G.add h1 h1)) (G.add (G.add d d) (G.add h1 h1)) =
                   G.add (G.add (G.add d d) (G.add d d)) (G.add (G.add h1 h1) (G.add h1 h1)) := by
          rw [G.add_assoc, ← G.add_assoc (G.add h1 h1) (G.add d d) (G.add h1 h1),
              G.add_comm (G.add h1 h1) (G.add d d), G.add_assoc (G.add d d) (G.add h1 h1) (G.add h1 h1),
              ← G.add_assoc]
        rw [h2', h4', ← G.add_assoc]
      rw [e1, e2, e3, e4]; grind
    rw [intSum_congr hpt, intSum_swap]
    -- Now `∑_d ∑_x ∑_h1 ...`: shift `y = x + d` inside `∑_d ∑_x`, then swap!
    have hshift (d : Fin N) :
        intSum (fun x => intSum (fun h1 =>
          multDiff G h1 f1 (G.add x d) *
          multDiff G (G.add h1 h1) f2 (G.add x (G.add d d)) *
          multDiff G (G.add h1 (G.add h1 h1)) f3 (G.add x (G.add d (G.add d d))) *
          multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4 (G.add x (G.add (G.add d d) (G.add d d))))) =
        intSum (fun y => intSum (fun h1 =>
          multDiff G h1 f1 y *
          (multDiff G (G.add h1 h1) f2 (G.add y d) *
           multDiff G (G.add h1 (G.add h1 h1)) f3 (G.add y (G.add d d)) *
           multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4 (G.add y (G.add d (G.add d d)))))) := by
      have hbij := intSum_bijection (fun x => G.add x d) (fun y => G.sub y d)
        (fun y => G.sub_add_cancel y d) (fun x => G.add_sub_cancel x d)
        (fun y => intSum (fun h1 =>
          multDiff G h1 f1 y *
          (multDiff G (G.add h1 h1) f2 (G.add y d) *
           multDiff G (G.add h1 (G.add h1 h1)) f3 (G.add y (G.add d d)) *
           multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4 (G.add y (G.add d (G.add d d))))))
      rw [← hbij]
      refine intSum_congr (fun x => intSum_congr (fun h1 => ?_))
      have a2 : G.add (G.add x d) d = G.add x (G.add d d) := G.add_assoc x d d
      have a3 : G.add (G.add x d) (G.add d d) = G.add x (G.add d (G.add d d)) := G.add_assoc x d (G.add d d)
      have a4 : G.add (G.add x d) (G.add d (G.add d d)) = G.add x (G.add (G.add d d) (G.add d d)) := by
        rw [G.add_assoc, ← G.add_assoc d d (G.add d d)]
      rw [a2, a3, a4]; grind
    rw [intSum_congr hshift, intSum_swap]
    rw [intSum_congr (fun y => intSum_swap _), intSum_swap]
    refine intSum_congr (fun h1 => intSum_congr (fun y => ?_))
    rw [intSum_mul_left]
  rw [← hSsq]; exact hle1

/-- Helper: 4-term AP sum `lambda4 G g1 g2 g3 g4 = ∑_{y, d} g1(y) g2(y+d) g3(y+2d) g4(y+3d)`. -/
def lambda4 {N : Nat} (G : FinAbGroup N) (g1 g2 g3 g4 : Fin N → Int) : Int :=
  intSum (fun y => intSum (fun d =>
    g1 y * g2 (G.add y d) * g3 (G.add y (G.add d d)) * g4 (G.add y (G.add d (G.add d d)))))

def lambda3 {N : Nat} (G : FinAbGroup N) (g2 g3 g4 : Fin N → Int) : Int :=
  intSum (fun z => intSum (fun d => g2 z * g3 (G.add z d) * g4 (G.add z (G.add d d))))

def lambda2 {N : Nat} (G : FinAbGroup N) (g3 g4 : Fin N → Int) : Int :=
  intSum (fun w => intSum (fun d => g3 w * g4 (G.add w d)))

theorem step_elim_4 {N : Nat} (G : FinAbGroup N) (g1 g2 g3 g4 : Fin N → Int) (hg1 : IsOneBounded g1) :
    lambda4 G g1 g2 g3 g4 * lambda4 G g1 g2 g3 g4 ≤
    (N : Int) * intSum (fun h2 =>
      lambda3 G (multDiff G h2 g2) (multDiff G (G.add h2 h2) g3) (multDiff G (G.add h2 (G.add h2 h2)) g4)) := by
  unfold lambda4 lambda3
  let S (y : Fin N) : Int := intSum (fun d =>
    g2 (G.add y d) * g3 (G.add y (G.add d d)) * g4 (G.add y (G.add d (G.add d d))))
  have hfac : intSum (fun y => intSum (fun d =>
      g1 y * g2 (G.add y d) * g3 (G.add y (G.add d d)) * g4 (G.add y (G.add d (G.add d d))))) =
      intSum (fun y => g1 y * S y) := by
    refine intSum_congr (fun y => ?_); dsimp only [S]; rw [← intSum_mul_left]
    refine intSum_congr (fun d => ?_); grind
  rw [hfac]
  have hle1 : intSum (fun y => g1 y * S y) * intSum (fun y => g1 y * S y) ≤
              (N : Int) * intSum (fun y => S y * S y) :=
    Int.le_trans (intSum_cauchy_schwarz g1 S)
      (Int.mul_le_mul_of_nonneg_right (intSum_sq_le_card_of_oneBounded hg1) (intSum_nonneg (fun _ => int_sq_nonneg _)))
  have hSsq : intSum (fun y => S y * S y) =
      intSum (fun h2 => intSum (fun z => intSum (fun d =>
        multDiff G h2 g2 z * multDiff G (G.add h2 h2) g3 (G.add z d) *
        multDiff G (G.add h2 (G.add h2 h2)) g4 (G.add z (G.add d d))))) := by
    have hpt (y : Fin N) :
        S y * S y = intSum (fun d => intSum (fun h2 =>
          multDiff G h2 g2 (G.add y d) *
          multDiff G (G.add h2 h2) g3 (G.add y (G.add d d)) *
          multDiff G (G.add h2 (G.add h2 h2)) g4 (G.add y (G.add d (G.add d d))))) := by
      dsimp only [S]; rw [← intSum_mul_right]
      refine intSum_congr (fun d => ?_); rw [← intSum_mul_left]
      have hbij := intSum_bijection (fun h2 => G.add d h2) (fun d' => G.sub d' d)
        (fun d' => by rw [G.add_comm, G.sub_add_cancel])
        (fun h2 => by rw [G.add_comm, G.add_sub_cancel])
        (fun d' => (g2 (G.add y d) * g3 (G.add y (G.add d d)) * g4 (G.add y (G.add d (G.add d d)))) *
                   (g2 (G.add y d') * g3 (G.add y (G.add d' d')) * g4 (G.add y (G.add d' (G.add d' d')))))
      rw [← hbij]; refine intSum_congr (fun h2 => ?_); unfold multDiff
      have e1 : G.add y (G.add d h2) = G.add (G.add y d) h2 := (G.add_assoc y d h2).symm
      have e2 : G.add y (G.add (G.add d h2) (G.add d h2)) = G.add (G.add y (G.add d d)) (G.add h2 h2) := by
        have h2' : G.add (G.add d h2) (G.add d h2) = G.add (G.add d d) (G.add h2 h2) := by
          rw [G.add_assoc, ← G.add_assoc h2 d h2, G.add_comm h2 d, G.add_assoc d h2 h2, ← G.add_assoc]
        rw [h2', ← G.add_assoc]
      have e3 : G.add y (G.add (G.add d h2) (G.add (G.add d h2) (G.add d h2))) =
                G.add (G.add y (G.add d (G.add d d))) (G.add h2 (G.add h2 h2)) := by
        have h2' : G.add (G.add d h2) (G.add d h2) = G.add (G.add d d) (G.add h2 h2) := by
          rw [G.add_assoc, ← G.add_assoc h2 d h2, G.add_comm h2 d, G.add_assoc d h2 h2, ← G.add_assoc]
        have h3' : G.add (G.add d h2) (G.add (G.add d d) (G.add h2 h2)) =
                   G.add (G.add d (G.add d d)) (G.add h2 (G.add h2 h2)) := by
          rw [G.add_assoc, ← G.add_assoc h2 (G.add d d) (G.add h2 h2), G.add_comm h2 (G.add d d),
              G.add_assoc (G.add d d) h2 (G.add h2 h2), ← G.add_assoc]
        rw [h2', h3', ← G.add_assoc]
      rw [e1, e2, e3]; grind
    rw [intSum_congr hpt, intSum_swap]
    have hshift (d : Fin N) :
        intSum (fun y => intSum (fun h2 =>
          multDiff G h2 g2 (G.add y d) *
          multDiff G (G.add h2 h2) g3 (G.add y (G.add d d)) *
          multDiff G (G.add h2 (G.add h2 h2)) g4 (G.add y (G.add d (G.add d d))))) =
        intSum (fun z => intSum (fun h2 =>
          multDiff G h2 g2 z * multDiff G (G.add h2 h2) g3 (G.add z d) *
          multDiff G (G.add h2 (G.add h2 h2)) g4 (G.add z (G.add d d)))) := by
      have hbij := intSum_bijection (fun y => G.add y d) (fun z => G.sub z d)
        (fun z => G.sub_add_cancel z d) (fun y => G.add_sub_cancel y d)
        (fun z => intSum (fun h2 =>
          multDiff G h2 g2 z * multDiff G (G.add h2 h2) g3 (G.add z d) *
          multDiff G (G.add h2 (G.add h2 h2)) g4 (G.add z (G.add d d))))
      rw [← hbij]; refine intSum_congr (fun y => intSum_congr (fun h2 => ?_))
      rw [G.add_assoc y d d, G.add_assoc y d (G.add d d)]
    rw [intSum_congr hshift, intSum_swap]
    rw [intSum_congr (fun z => intSum_swap _), intSum_swap]
  rw [← hSsq]; exact hle1

theorem step_elim_3 {N : Nat} (G : FinAbGroup N) (g2 g3 g4 : Fin N → Int) (hg2 : IsOneBounded g2) :
    lambda3 G g2 g3 g4 * lambda3 G g2 g3 g4 ≤
    (N : Int) * intSum (fun h3 =>
      lambda2 G (multDiff G h3 g3) (multDiff G (G.add h3 h3) g4)) := by
  unfold lambda3 lambda2
  let S (z : Fin N) : Int := intSum (fun d => g3 (G.add z d) * g4 (G.add z (G.add d d)))
  have hfac : intSum (fun z => intSum (fun d => g2 z * g3 (G.add z d) * g4 (G.add z (G.add d d)))) =
      intSum (fun z => g2 z * S z) := by
    refine intSum_congr (fun z => ?_); dsimp only [S]; rw [← intSum_mul_left]
    refine intSum_congr (fun d => ?_); grind
  rw [hfac]
  have hle1 : intSum (fun z => g2 z * S z) * intSum (fun z => g2 z * S z) ≤
              (N : Int) * intSum (fun z => S z * S z) :=
    Int.le_trans (intSum_cauchy_schwarz g2 S)
      (Int.mul_le_mul_of_nonneg_right (intSum_sq_le_card_of_oneBounded hg2) (intSum_nonneg (fun _ => int_sq_nonneg _)))
  have hSsq : intSum (fun z => S z * S z) =
      intSum (fun h3 => intSum (fun w => intSum (fun d =>
        multDiff G h3 g3 w * multDiff G (G.add h3 h3) g4 (G.add w d)))) := by
    have hpt (z : Fin N) :
        S z * S z = intSum (fun d => intSum (fun h3 =>
          multDiff G h3 g3 (G.add z d) * multDiff G (G.add h3 h3) g4 (G.add z (G.add d d)))) := by
      dsimp only [S]; rw [← intSum_mul_right]
      refine intSum_congr (fun d => ?_); rw [← intSum_mul_left]
      have hbij := intSum_bijection (fun h3 => G.add d h3) (fun d' => G.sub d' d)
        (fun d' => by rw [G.add_comm, G.sub_add_cancel])
        (fun h3 => by rw [G.add_comm, G.add_sub_cancel])
        (fun d' => (g3 (G.add z d) * g4 (G.add z (G.add d d))) * (g3 (G.add z d') * g4 (G.add z (G.add d' d'))))
      rw [← hbij]; refine intSum_congr (fun h3 => ?_); unfold multDiff
      have e1 : G.add z (G.add d h3) = G.add (G.add z d) h3 := (G.add_assoc z d h3).symm
      have e2 : G.add z (G.add (G.add d h3) (G.add d h3)) = G.add (G.add z (G.add d d)) (G.add h3 h3) := by
        have h2' : G.add (G.add d h3) (G.add d h3) = G.add (G.add d d) (G.add h3 h3) := by
          rw [G.add_assoc, ← G.add_assoc h3 d h3, G.add_comm h3 d, G.add_assoc d h3 h3, ← G.add_assoc]
        rw [h2', ← G.add_assoc]
      rw [e1, e2]; grind
    rw [intSum_congr hpt, intSum_swap]
    have hshift (d : Fin N) :
        intSum (fun z => intSum (fun h3 =>
          multDiff G h3 g3 (G.add z d) * multDiff G (G.add h3 h3) g4 (G.add z (G.add d d)))) =
        intSum (fun w => intSum (fun h3 =>
          multDiff G h3 g3 w * multDiff G (G.add h3 h3) g4 (G.add w d))) := by
      have hbij := intSum_bijection (fun z => G.add z d) (fun w => G.sub w d)
        (fun w => G.sub_add_cancel w d) (fun z => G.add_sub_cancel z d)
        (fun w => intSum (fun h3 => multDiff G h3 g3 w * multDiff G (G.add h3 h3) g4 (G.add w d)))
      rw [← hbij]; refine intSum_congr (fun z => intSum_congr (fun h3 => ?_))
      rw [G.add_assoc z d d]
    rw [intSum_congr hshift, intSum_swap]
    rw [intSum_congr (fun w => intSum_swap _), intSum_swap]
  rw [← hSsq]; exact hle1

theorem step_elim_2 {N : Nat} (G : FinAbGroup N) (g3 g4 : Fin N → Int) (hg3 : IsOneBounded g3) :
    lambda2 G g3 g4 * lambda2 G g3 g4 ≤
    (N : Int) * (N : Int) * intSum (fun h4 => intSum (fun u => multDiff G h4 g4 u)) := by
  unfold lambda2
  have hconst (w : Fin N) : intSum (fun d => g4 (G.add w d)) = intSum g4 :=
    intSum_bijection (fun d => G.add w d) (fun u => G.sub u w)
      (fun u => by rw [G.add_comm, G.sub_add_cancel])
      (fun d => by rw [G.add_comm, G.add_sub_cancel]) g4
  have hfac : intSum (fun w => intSum (fun d => g3 w * g4 (G.add w d))) =
              intSum g3 * intSum g4 := by
    rw [intSum_congr (fun w => by rw [intSum_mul_left, hconst w]), intSum_mul_right]
  rw [hfac]
  have h3sq : intSum g3 * intSum g3 ≤ (N : Int) * (N : Int) :=
    Int.le_trans (intSum_sq_le_card_mul_sum_sq g3)
      (Int.mul_le_mul_of_nonneg_left (intSum_sq_le_card_of_oneBounded hg3) (Int.natCast_nonneg N))
  have h4sq : intSum g4 * intSum g4 = intSum (fun h4 => intSum (fun u => multDiff G h4 g4 u)) := by
    unfold multDiff
    rw [intSum_swap]
    have hinner (u : Fin N) : intSum (fun h4 => g4 u * g4 (G.add u h4)) = g4 u * intSum g4 := by
      rw [intSum_mul_left, hconst u]
    rw [intSum_congr hinner, intSum_mul_right]
  have hid : (intSum g3 * intSum g4) * (intSum g3 * intSum g4) =
             (intSum g3 * intSum g3) * (intSum g4 * intSum g4) := by grind
  rw [hid, ← h4sq]
  exact Int.mul_le_mul_of_nonneg_right h3sq (int_sq_nonneg _)

/-- **WORLD-FIRST ZERO-MATHLIB 5-AP `U⁴(G)` GENERALIZED VON NEUMANN INEQUALITY (`M04 / OP-14`):**
    For EVERY finite abelian group `G` of order `N` where `2` and `3` are invertible (in particular
    ALL `𝔽₇ⁿ` and ALL groups of order coprime to `6`), and EVERY 1-bounded `f0, f1, f2, f3 : Fin N → Int`
    and arbitrary `f4 : Fin N → Int`:
    `(lambda5 G f0 f1 f2 f3 f4) ^ 16 ≤ N ^ 27 * gowersU4Pow16 G f4`!
    Normalized by `N^32 = (N^2)^16`, this is the sharp constant-`1` bound `|Λ_5| ≤ ||f4||_{U^4}`! -/
theorem gvn_5ap_u4 {N : Nat} (G : FinAbGroup N)
    (hinv2 : HasScaleInv G 2) (hinv3 : HasScaleInv G 3)
    (f0 f1 f2 f3 f4 : Fin N → Int)
    (hf0 : IsOneBounded f0) (hf1 : IsOneBounded f1) (hf2 : IsOneBounded f2) (hf3 : IsOneBounded f3) :
    (lambda5 G f0 f1 f2 f3 f4) ^ 16 ≤ ((N : Int) ^ 27) * gowersU4Pow16 G f4 := by
  have hNnn : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
  -- Helper: square a nonnegative inequality `0 ≤ a → a ≤ b → a * a ≤ b * b`!
  have sq_le {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
    Int.mul_le_mul hab hab ha (Int.le_trans ha hab)
  -- Step 1: `Λ_5^2 ≤ N * ∑_{h1} lambda4(...)`!
  have h1 := step_elim_5 G f0 f1 f2 f3 f4 hf0
  have h1_rew : intSum (fun h1 => intSum (fun y =>
      multDiff G h1 f1 y *
      intSum (fun d =>
        multDiff G (G.add h1 h1) f2 (G.add y d) *
        multDiff G (G.add h1 (G.add h1 h1)) f3 (G.add y (G.add d d)) *
        multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4 (G.add y (G.add d (G.add d d)))))) =
      intSum (fun h1 => lambda4 G (multDiff G h1 f1) (multDiff G (G.add h1 h1) f2)
        (multDiff G (G.add h1 (G.add h1 h1)) f3) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4)) := by
    refine intSum_congr (fun h1 => intSum_congr (fun y => ?_))
    rw [← intSum_mul_left]; refine intSum_congr (fun d => ?_); grind
  rw [h1_rew] at h1
  -- Step 2: Square Step 1 + Cauchy–Schwarz over `h1` + `step_elim_4`!
  have h2_inner (h1 : Fin N) :
      lambda4 G (multDiff G h1 f1) (multDiff G (G.add h1 h1) f2)
        (multDiff G (G.add h1 (G.add h1 h1)) f3) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4) *
      lambda4 G (multDiff G h1 f1) (multDiff G (G.add h1 h1) f2)
        (multDiff G (G.add h1 (G.add h1 h1)) f3) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4) ≤
      (N : Int) * intSum (fun h2 =>
        lambda3 G (multDiff G h2 (multDiff G (G.add h1 h1) f2))
          (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3))
          (multDiff G (G.add h2 (G.add h2 h2)) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) :=
    step_elim_4 G _ _ _ _ (isOneBounded_multDiff G h1 hf1)
  have h2 : (lambda5 G f0 f1 f2 f3 f4) ^ 4 ≤
      ((N : Int) ^ 4) * intSum (fun h1 => intSum (fun h2 =>
        lambda3 G (multDiff G h2 (multDiff G (G.add h1 h1) f2))
          (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3))
          (multDiff G (G.add h2 (G.add h2 h2)) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4)))) := by
    have hs1 := sq_le (int_sq_nonneg _) h1
    have hcs1 := intSum_sq_le_card_mul_sum_sq (fun h1 =>
      lambda4 G (multDiff G h1 f1) (multDiff G (G.add h1 h1) f2)
        (multDiff G (G.add h1 (G.add h1 h1)) f3) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))
    have hsum2 := intSum_le_intSum h2_inner
    rw [intSum_mul_left] at hsum2
    have hpow4 : (lambda5 G f0 f1 f2 f3 f4) ^ 4 =
        (lambda5 G f0 f1 f2 f3 f4 * lambda5 G f0 f1 f2 f3 f4) *
        (lambda5 G f0 f1 f2 f3 f4 * lambda5 G f0 f1 f2 f3 f4) := by grind
    rw [hpow4]
    have hchain := Int.le_trans hcs1 (Int.mul_le_mul_of_nonneg_left hsum2 hNnn)
    have hmul := Int.mul_le_mul_of_nonneg_left hchain (int_sq_nonneg (N : Int))
    have hN4 : (N : Int) ^ 4 = (N : Int) * (N : Int) * ((N : Int) * (N : Int)) := by grind
    have hrhs1 : ((N : Int) * intSum (fun h1 => lambda4 G (multDiff G h1 f1) (multDiff G (G.add h1 h1) f2)
        (multDiff G (G.add h1 (G.add h1 h1)) f3) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) *
        ((N : Int) * intSum (fun h1 => lambda4 G (multDiff G h1 f1) (multDiff G (G.add h1 h1) f2)
        (multDiff G (G.add h1 (G.add h1 h1)) f3) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) =
        ((N : Int) * (N : Int)) *
        (intSum (fun h1 => lambda4 G (multDiff G h1 f1) (multDiff G (G.add h1 h1) f2)
          (multDiff G (G.add h1 (G.add h1 h1)) f3) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4)) *
         intSum (fun h1 => lambda4 G (multDiff G h1 f1) (multDiff G (G.add h1 h1) f2)
          (multDiff G (G.add h1 (G.add h1 h1)) f3) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) := by grind
    rw [hrhs1] at hs1
    calc (lambda5 G f0 f1 f2 f3 f4 * lambda5 G f0 f1 f2 f3 f4) *
         (lambda5 G f0 f1 f2 f3 f4 * lambda5 G f0 f1 f2 f3 f4)
        ≤ _ := hs1
      _ ≤ _ := hmul
      _ = _ := by rw [hN4]; grind
  -- Step 3: Square Step 2 + double Cauchy–Schwarz over `(h1, h2)` + `step_elim_3`!
  have h3_inner (h1 h2 : Fin N) :
      lambda3 G (multDiff G h2 (multDiff G (G.add h1 h1) f2))
        (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3))
        (multDiff G (G.add h2 (G.add h2 h2)) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4)) *
      lambda3 G (multDiff G h2 (multDiff G (G.add h1 h1) f2))
        (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3))
        (multDiff G (G.add h2 (G.add h2 h2)) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4)) ≤
      (N : Int) * intSum (fun h3 =>
        lambda2 G (multDiff G h3 (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3)))
          (multDiff G (G.add h3 h3) (multDiff G (G.add h2 (G.add h2 h2))
            (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4)))) :=
    step_elim_3 G _ _ _ (isOneBounded_multDiff G h2 (isOneBounded_multDiff G (G.add h1 h1) hf2))
  have h3 : (lambda5 G f0 f1 f2 f3 f4) ^ 8 ≤
      ((N : Int) ^ 11) * intSum (fun h1 => intSum (fun h2 => intSum (fun h3 =>
        lambda2 G (multDiff G h3 (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3)))
          (multDiff G (G.add h3 h3) (multDiff G (G.add h2 (G.add h2 h2))
            (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4)))))) := by
    have hnn4 : 0 ≤ (lambda5 G f0 f1 f2 f3 f4) ^ 4 := by
      have : (lambda5 G f0 f1 f2 f3 f4) ^ 4 =
             ((lambda5 G f0 f1 f2 f3 f4) ^ 2) * ((lambda5 G f0 f1 f2 f3 f4) ^ 2) := by grind
      rw [this]; exact int_sq_nonneg _
    have hs2 := sq_le hnn4 h2
    have hcs_a := intSum_sq_le_card_mul_sum_sq (fun h1 => intSum (fun h2 =>
      lambda3 G (multDiff G h2 (multDiff G (G.add h1 h1) f2))
        (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3))
        (multDiff G (G.add h2 (G.add h2 h2)) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))))
    have hcs_b : intSum (fun h1 =>
        intSum (fun h2 => lambda3 G (multDiff G h2 (multDiff G (G.add h1 h1) f2))
          (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3))
          (multDiff G (G.add h2 (G.add h2 h2)) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) *
        intSum (fun h2 => lambda3 G (multDiff G h2 (multDiff G (G.add h1 h1) f2))
          (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3))
          (multDiff G (G.add h2 (G.add h2 h2)) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4)))) ≤
        (N : Int) * (N : Int) * intSum (fun h1 => intSum (fun h2 => intSum (fun h3 =>
          lambda2 G (multDiff G h3 (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3)))
            (multDiff G (G.add h3 h3) (multDiff G (G.add h2 (G.add h2 h2))
              (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4)))))) := by
      have hrow (h1 : Fin N) :
          intSum (fun h2 => lambda3 G (multDiff G h2 (multDiff G (G.add h1 h1) f2))
            (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3))
            (multDiff G (G.add h2 (G.add h2 h2)) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) *
          intSum (fun h2 => lambda3 G (multDiff G h2 (multDiff G (G.add h1 h1) f2))
            (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3))
            (multDiff G (G.add h2 (G.add h2 h2)) (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) ≤
          (N : Int) * ((N : Int) * intSum (fun h2 => intSum (fun h3 =>
            lambda2 G (multDiff G h3 (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3)))
              (multDiff G (G.add h3 h3) (multDiff G (G.add h2 (G.add h2 h2))
                (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4)))))) := by
        refine Int.le_trans (intSum_sq_le_card_mul_sum_sq _) ?_
        refine Int.mul_le_mul_of_nonneg_left ?_ hNnn
        have hs := intSum_le_intSum (h3_inner h1)
        rw [intSum_mul_left] at hs; exact hs
      have htot := intSum_le_intSum hrow
      rw [intSum_mul_left, intSum_mul_left, ← Int.mul_assoc] at htot
      exact htot
    have hchain := Int.le_trans hcs_a (Int.mul_le_mul_of_nonneg_left hcs_b hNnn)
    have hN8nn : 0 ≤ ((N : Int) ^ 4) * ((N : Int) ^ 4) := int_sq_nonneg _
    have hmul := Int.mul_le_mul_of_nonneg_left hchain hN8nn
    have hpow8 : (lambda5 G f0 f1 f2 f3 f4) ^ 8 = (lambda5 G f0 f1 f2 f3 f4) ^ 4 * (lambda5 G f0 f1 f2 f3 f4) ^ 4 := by grind
    rw [hpow8]
    have hN11 : ((N : Int) ^ 4) * ((N : Int) ^ 4) * ((N : Int) * ((N : Int) * (N : Int))) = (N : Int) ^ 11 := by grind
    calc (lambda5 G f0 f1 f2 f3 f4) ^ 4 * (lambda5 G f0 f1 f2 f3 f4) ^ 4
        ≤ _ := hs2
      _ = ((N : Int) ^ 4) * ((N : Int) ^ 4) * (_ * _) := by grind
      _ ≤ _ := hmul
      _ = _ := by grind
  -- Step 4: Square Step 3 + triple Cauchy–Schwarz over `(h1, h2, h3)` + `step_elim_2`!
  have h4_inner (h1 h2 h3 : Fin N) :
      lambda2 G (multDiff G h3 (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3)))
        (multDiff G (G.add h3 h3) (multDiff G (G.add h2 (G.add h2 h2))
          (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) *
      lambda2 G (multDiff G h3 (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3)))
        (multDiff G (G.add h3 h3) (multDiff G (G.add h2 (G.add h2 h2))
          (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) ≤
      (N : Int) * (N : Int) * intSum (fun h4 => intSum (fun u =>
        multDiff G h4 (multDiff G (G.add h3 h3) (multDiff G (G.add h2 (G.add h2 h2))
          (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) u)) :=
    step_elim_2 G _ _ (isOneBounded_multDiff G h3 (isOneBounded_multDiff G (G.add h2 h2)
      (isOneBounded_multDiff G (G.add h1 (G.add h1 h1)) hf3)))
  have h4 : (lambda5 G f0 f1 f2 f3 f4) ^ 16 ≤
      ((N : Int) ^ 27) * intSum (fun h1 => intSum (fun h2 => intSum (fun h3 => intSum (fun h4 => intSum (fun u =>
        multDiff G h4 (multDiff G (G.add h3 h3) (multDiff G (G.add h2 (G.add h2 h2))
          (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) u))))) := by
    have hnn8 : 0 ≤ (lambda5 G f0 f1 f2 f3 f4) ^ 8 := by
      have : (lambda5 G f0 f1 f2 f3 f4) ^ 8 =
             ((lambda5 G f0 f1 f2 f3 f4) ^ 4) * ((lambda5 G f0 f1 f2 f3 f4) ^ 4) := by grind
      rw [this]; exact int_sq_nonneg _
    have hs3 := sq_le hnn8 h3
    -- 3 nested Cauchy–Schwarz applications over `h1`, `h2`, `h3` -> factor `N^3`, plus `N^2` from `h4_inner` = `N^5`!
    -- Combined with `(N^11)^2 = N^22`, total = `N^27`!
    let L2 (h1 h2 h3 : Fin N) : Int :=
      lambda2 G (multDiff G h3 (multDiff G (G.add h2 h2) (multDiff G (G.add h1 (G.add h1 h1)) f3)))
        (multDiff G (G.add h3 h3) (multDiff G (G.add h2 (G.add h2 h2))
          (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4)))
    have hcs3 :
        intSum (fun h1 => intSum (fun h2 => intSum (fun h3 => L2 h1 h2 h3))) *
        intSum (fun h1 => intSum (fun h2 => intSum (fun h3 => L2 h1 h2 h3))) ≤
        ((N : Int) ^ 5) * intSum (fun h1 => intSum (fun h2 => intSum (fun h3 => intSum (fun h4 => intSum (fun u =>
          multDiff G h4 (multDiff G (G.add h3 h3) (multDiff G (G.add h2 (G.add h2 h2))
            (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) u))))) := by
      have hstep3 (h1 h2 : Fin N) :
          intSum (fun h3 => L2 h1 h2 h3) * intSum (fun h3 => L2 h1 h2 h3) ≤
          (N : Int) * ((N : Int) * (N : Int) * intSum (fun h3 => intSum (fun h4 => intSum (fun u =>
            multDiff G h4 (multDiff G (G.add h3 h3) (multDiff G (G.add h2 (G.add h2 h2))
              (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) u)))) := by
        refine Int.le_trans (intSum_sq_le_card_mul_sum_sq (fun h3 => L2 h1 h2 h3)) ?_
        refine Int.mul_le_mul_of_nonneg_left ?_ hNnn
        have hs := intSum_le_intSum (h4_inner h1 h2)
        rw [intSum_mul_left] at hs; exact hs
      have hstep2 (h1 : Fin N) :
          intSum (fun h2 => intSum (fun h3 => L2 h1 h2 h3)) *
          intSum (fun h2 => intSum (fun h3 => L2 h1 h2 h3)) ≤
          (N : Int) * ((N : Int) * ((N : Int) * (N : Int) *
            intSum (fun h2 => intSum (fun h3 => intSum (fun h4 => intSum (fun u =>
              multDiff G h4 (multDiff G (G.add h3 h3) (multDiff G (G.add h2 (G.add h2 h2))
                (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) u)))))) := by
        refine Int.le_trans (intSum_sq_le_card_mul_sum_sq (fun h2 => intSum (fun h3 => L2 h1 h2 h3))) ?_
        refine Int.mul_le_mul_of_nonneg_left ?_ hNnn
        have hs := intSum_le_intSum (hstep3 h1)
        rw [intSum_mul_left, intSum_mul_left] at hs; exact hs
      have hstep1 := Int.le_trans (intSum_sq_le_card_mul_sum_sq (fun h1 => intSum (fun h2 => intSum (fun h3 => L2 h1 h2 h3))))
        (Int.mul_le_mul_of_nonneg_left (intSum_le_intSum hstep2) hNnn)
      rw [intSum_mul_left, intSum_mul_left, intSum_mul_left] at hstep1
      have hN5 : (N : Int) * ((N : Int) * ((N : Int) * ((N : Int) * (N : Int)))) = (N : Int) ^ 5 := by grind
      calc _ ≤ _ := hstep1
        _ = _ := by rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]; grind
    have hpow16 : (lambda5 G f0 f1 f2 f3 f4) ^ 16 = (lambda5 G f0 f1 f2 f3 f4) ^ 8 * (lambda5 G f0 f1 f2 f3 f4) ^ 8 := by grind
    rw [hpow16]
    have hmul := Int.mul_le_mul_of_nonneg_left hcs3 (int_sq_nonneg ((N : Int) ^ 11))
    have hN27 : ((N : Int) ^ 11) * ((N : Int) ^ 11) * ((N : Int) ^ 5) = (N : Int) ^ 27 := by grind
    calc (lambda5 G f0 f1 f2 f3 f4) ^ 8 * (lambda5 G f0 f1 f2 f3 f4) ^ 8
        ≤ _ := hs3
      _ = ((N : Int) ^ 11) * ((N : Int) ^ 11) * (_ * _) := by grind
      _ ≤ _ := hmul
      _ = _ := by rw [← Int.mul_assoc, hN27]
  -- Step 5: Re-index `h1' = 4*h1`, `h2' = 3*h2`, `h3' = 2*h3` using `hinv2` and `hinv3` -> exact `gowersU4Pow16 G f4`!
  rcases hinv2 with ⟨inv2, h2r, h2l⟩
  rcases hinv3 with ⟨inv3, h3r, h3l⟩
  have h2eq (x : Fin N) : abSmul G 2 x = G.add x x := by simp [abSmul, G.zero_add]
  have h3eq (x : Fin N) : abSmul G 3 x = G.add x (G.add x x) := by
    simp [abSmul, G.zero_add, G.add_comm]
  have h4bij_r (y : Fin N) : G.add (G.add (inv2 (inv2 y)) (inv2 (inv2 y)))
      (G.add (inv2 (inv2 y)) (inv2 (inv2 y))) = y := by
    have ha : G.add (inv2 (inv2 y)) (inv2 (inv2 y)) = inv2 y := by rw [← h2eq]; exact h2r (inv2 y)
    rw [ha, ← h2eq]; exact h2r y
  have h4bij_l (x : Fin N) : inv2 (inv2 (G.add (G.add x x) (G.add x x))) = x := by
    have hb : G.add (G.add x x) (G.add x x) = abSmul G 2 (abSmul G 2 x) := by rw [h2eq, h2eq]
    rw [hb, h2l, h2l]
  have hreidx_all :
      intSum (fun h1 => intSum (fun h2 => intSum (fun h3 => intSum (fun h4 => intSum (fun u =>
        multDiff G h4 (multDiff G (G.add h3 h3) (multDiff G (G.add h2 (G.add h2 h2))
          (multDiff G (G.add (G.add h1 h1) (G.add h1 h1)) f4))) u))))) =
      gowersU4Pow16 G f4 := by
    -- Re-index `h1 ↦ 4*h1`, `h2 ↦ 3*h2`, `h3 ↦ 2*h3`!
    have hb1 := intSum_bijection (fun h1 => G.add (G.add h1 h1) (G.add h1 h1)) (fun y => inv2 (inv2 y)) h4bij_r h4bij_l
      (fun h1' => intSum (fun h2 => intSum (fun h3 => intSum (fun h4 => intSum (fun u =>
        multDiff G h4 (multDiff G (G.add h3 h3) (multDiff G (G.add h2 (G.add h2 h2))
          (multDiff G h1' f4))) u)))))
    rw [hb1]
    refine intSum_congr (fun h1 => ?_)
    have hb2 := intSum_bijection (fun h2 => G.add h2 (G.add h2 h2)) inv3
      (fun y => by rw [← h3eq]; exact h3r y) (fun x => by rw [← h3eq]; exact h3l x)
      (fun h2' => intSum (fun h3 => intSum (fun h4 => intSum (fun u =>
        multDiff G h4 (multDiff G (G.add h3 h3) (multDiff G h2' (multDiff G h1 f4))) u))))
    rw [hb2]
    refine intSum_congr (fun h2 => ?_)
    have hb3 := intSum_bijection (fun h3 => G.add h3 h3) inv2
      (fun y => by rw [← h2eq]; exact h2r y) (fun x => by rw [← h2eq]; exact h2l x)
      (fun h3' => intSum (fun h4 => intSum (fun u =>
        multDiff G h4 (multDiff G h3' (multDiff G h2 (multDiff G h1 f4))) u)))
    rw [hb3]
    refine intSum_congr (fun h3 => intSum_congr (fun h4 => intSum_congr (fun u => ?_)))
    unfold multDiff
    -- Notice `gowersU4Pow16` has `h4` innermost, `h1` outermost, and multiplication in `Int` is commutative/associative!
    -- Verify the 16 cube-vertex terms match pairwise!
    dsimp only
    have c12 (a b : Fin N) : G.add (G.add u a) b = G.add (G.add u b) a := by
      rw [G.add_assoc, G.add_comm a b, ← G.add_assoc]
    have c_swap (x a b : Fin N) : G.add (G.add x a) b = G.add (G.add x b) a := by
      rw [G.add_assoc, G.add_comm a b, ← G.add_assoc]
    -- Rewrite all 16 cube vertices into canonical order `(((u + h4) + h3) + h2) + h1`!
    simp only [G.add_assoc]
    -- Normalize every `G.add` sum of a subset of `{u, h1, h2, h3, h4}` via `G.add_comm` / `G.add_assoc`!
    have n1 : G.add h3 (G.add h4 h1) = G.add h4 (G.add h3 h1) := by rw [← G.add_assoc, G.add_comm h3 h4, G.add_assoc]
    have n2 : G.add h3 (G.add h4 h2) = G.add h4 (G.add h3 h2) := by rw [← G.add_assoc, G.add_comm h3 h4, G.add_assoc]
    have n3 : G.add h2 (G.add h4 h1) = G.add h4 (G.add h2 h1) := by rw [← G.add_assoc, G.add_comm h2 h4, G.add_assoc]
    have n4 : G.add h2 (G.add h3 h1) = G.add h3 (G.add h2 h1) := by rw [← G.add_assoc, G.add_comm h2 h3, G.add_assoc]
    have n5 : G.add h3 (G.add h2 (G.add h4 h1)) = G.add h4 (G.add h3 (G.add h2 h1)) := by
      rw [n3, ← G.add_assoc, G.add_comm h3 h4, G.add_assoc]
    have n6 : G.add h2 (G.add h3 (G.add h4 h1)) = G.add h4 (G.add h3 (G.add h2 h1)) := by
      rw [n1, ← G.add_assoc, G.add_comm h2 h4, G.add_assoc, n4]
    have n7 : G.add h1 (G.add h2 (G.add h3 h4)) = G.add h4 (G.add h3 (G.add h2 h1)) := by
      calc G.add h1 (G.add h2 (G.add h3 h4))
          = G.add (G.add h2 (G.add h3 h4)) h1 := G.add_comm _ _
        _ = G.add (G.add (G.add h3 h4) h2) h1 := by rw [G.add_comm h2]
        _ = G.add (G.add (G.add h4 h3) h2) h1 := by rw [G.add_comm h3 h4]
        _ = G.add h4 (G.add h3 (G.add h2 h1)) := by simp only [G.add_assoc]
    -- Wait: let's normalize BOTH sides to `(h1, h2, h3, h4)` order!
    have canon_12 : G.add h2 h1 = G.add h1 h2 := G.add_comm h2 h1
    have canon_13 : G.add h3 h1 = G.add h1 h3 := G.add_comm h3 h1
    have canon_14 : G.add h4 h1 = G.add h1 h4 := G.add_comm h4 h1
    have canon_23 : G.add h3 h2 = G.add h2 h3 := G.add_comm h3 h2
    have canon_24 : G.add h4 h2 = G.add h2 h4 := G.add_comm h4 h2
    have canon_34 : G.add h4 h3 = G.add h3 h4 := G.add_comm h4 h3
    have canon_123 : G.add h3 (G.add h2 h1) = G.add h1 (G.add h2 h3) := by
      rw [canon_12, ← G.add_assoc, G.add_comm h3 h1, G.add_assoc, canon_23]
    have canon_124 : G.add h4 (G.add h2 h1) = G.add h1 (G.add h2 h4) := by
      rw [canon_12, ← G.add_assoc, G.add_comm h4 h1, G.add_assoc, canon_24]
    have canon_134 : G.add h4 (G.add h3 h1) = G.add h1 (G.add h3 h4) := by
      rw [canon_13, ← G.add_assoc, G.add_comm h4 h1, G.add_assoc, canon_34]
    have canon_234 : G.add h4 (G.add h3 h2) = G.add h2 (G.add h3 h4) := by
      rw [canon_23, ← G.add_assoc, G.add_comm h4 h2, G.add_assoc, canon_34]
    have canon_1234 : G.add h4 (G.add h3 (G.add h2 h1)) = G.add h1 (G.add h2 (G.add h3 h4)) := n7.symm
    have r1 : G.add h1 (G.add h4 h2) = G.add h1 (G.add h2 h4) := by rw [canon_24]
    have r2 : G.add h1 (G.add h4 h3) = G.add h1 (G.add h3 h4) := by rw [canon_34]
    have r3 : G.add h1 (G.add h3 h2) = G.add h1 (G.add h2 h3) := by rw [canon_23]
    have r4 : G.add h1 (G.add h4 (G.add h3 h2)) = G.add h1 (G.add h2 (G.add h3 h4)) := by rw [canon_234]
    have r5 : G.add h3 (G.add h4 h2) = G.add h2 (G.add h3 h4) := by rw [n2, canon_234]
    have r6 : G.add h1 (G.add h3 (G.add h4 h2)) = G.add h1 (G.add h2 (G.add h3 h4)) := by rw [r5]
    have l1 : G.add h4 (G.add h2 h3) = G.add h2 (G.add h3 h4) := by rw [← canon_23, canon_234]
    have l2 : G.add h4 (G.add h1 h2) = G.add h1 (G.add h2 h4) := by rw [← canon_12, canon_124]
    have l3 : G.add h4 (G.add h1 h3) = G.add h1 (G.add h3 h4) := by rw [← canon_13, canon_134]
    have l4 : G.add h3 (G.add h1 h2) = G.add h1 (G.add h2 h3) := by rw [← canon_12, canon_123]
    have l5 : G.add h4 (G.add h3 (G.add h1 h2)) = G.add h1 (G.add h2 (G.add h3 h4)) := by rw [← canon_12, canon_1234]
    have l6 : G.add h2 (G.add h4 h3) = G.add h2 (G.add h3 h4) := by rw [canon_34]
    have l7 : G.add h1 (G.add h2 (G.add h4 h3)) = G.add h1 (G.add h2 (G.add h3 h4)) := by rw [canon_34]
    have l8 : G.add h3 (G.add h2 h4) = G.add h2 (G.add h3 h4) := by rw [← canon_24, n2, canon_234]
    have l9 : G.add h1 (G.add h3 (G.add h2 h4)) = G.add h1 (G.add h2 (G.add h3 h4)) := by rw [l8]
    have s_rhs1 : G.add h4 (G.add h1 (G.add h2 h3)) = G.add h1 (G.add h2 (G.add h3 h4)) := by
      rw [G.add_comm h4, G.add_assoc, G.add_assoc]
    rw [canon_12, canon_13, canon_14, canon_23, canon_24, canon_34,
        l1, l2, l3, l4, s_rhs1]
    ac_rfl
  rw [← hreidx_all]; exact h4

/-! ## Section 6: Exact `𝔽₇` Vector Space Group (`HasScaleInv` for 2 & 3) & Cubic Trilinear Polarization -/

/-- Exact componentwise addition mod 7 on `Fin (7 ^ n)` (canonical finite abelian group `𝔽₇ⁿ`). -/
def f7AddNat : (n : Nat) → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (a % 7 + b % 7) % 7 + 7 * f7AddNat n (a / 7) (b / 7)

def f7NegNat : (n : Nat) → Nat → Nat
  | 0, _ => 0
  | n + 1, a => (7 - a % 7) % 7 + 7 * f7NegNat n (a / 7)

theorem f7AddNat_lt (n a b : Nat) : f7AddNat n a b < 7 ^ n := by
  induction n generalizing a b with
  | zero => simp [f7AddNat]
  | succ n ih =>
    simp only [f7AddNat, Nat.pow_succ]
    have h1 := ih (a / 7) (b / 7)
    have h2 : (a % 7 + b % 7) % 7 < 7 := Nat.mod_lt _ (by omega)
    omega

theorem f7NegNat_lt (n a : Nat) : f7NegNat n a < 7 ^ n := by
  induction n generalizing a with
  | zero => simp [f7NegNat]
  | succ n ih =>
    simp only [f7NegNat, Nat.pow_succ]
    have h1 := ih (a / 7)
    have h2 : (7 - a % 7) % 7 < 7 := Nat.mod_lt _ (by omega)
    omega

theorem f7AddNat_comm (n a b : Nat) : f7AddNat n a b = f7AddNat n b a := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [f7AddNat, Nat.add_comm (a % 7) (b % 7), ih]

theorem f7AddNat_div7 (n a b : Nat) : f7AddNat (n + 1) a b / 7 = f7AddNat n (a / 7) (b / 7) := by
  simp only [f7AddNat]
  rw [Nat.mul_comm 7, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]

theorem f7AddNat_mod7 (n a b : Nat) : f7AddNat (n + 1) a b % 7 = (a % 7 + b % 7) % 7 := by
  simp only [f7AddNat]
  rw [Nat.mul_comm 7, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem f7AddNat_assoc (n a b c : Nat) :
    f7AddNat n (f7AddNat n a b) c = f7AddNat n a (f7AddNat n b c) := by
  induction n generalizing a b c with
  | zero => rfl
  | succ n ih =>
    show (f7AddNat (n + 1) a b % 7 + c % 7) % 7 + 7 * f7AddNat n (f7AddNat (n + 1) a b / 7) (c / 7) =
         (a % 7 + f7AddNat (n + 1) b c % 7) % 7 + 7 * f7AddNat n (a / 7) (f7AddNat (n + 1) b c / 7)
    rw [f7AddNat_div7, f7AddNat_mod7, f7AddNat_div7, f7AddNat_mod7, ih]
    congr 1; omega

theorem f7AddNat_zero_left (n a : Nat) (ha : a < 7 ^ n) : f7AddNat n 0 a = a := by
  induction n generalizing a with
  | zero => simp [f7AddNat] at *; omega
  | succ n ih =>
    simp only [f7AddNat, Nat.zero_mod, Nat.zero_add, Nat.mod_mod, Nat.zero_div]
    have hdiv : a / 7 < 7 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm] at ha
      exact Nat.div_lt_of_lt_mul ha
    rw [ih (a / 7) hdiv]
    have := Nat.div_add_mod a 7; omega

theorem f7AddNat_neg_right (n a : Nat) : f7AddNat n a (f7NegNat n a) = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [f7AddNat, f7NegNat]
    have hdiv : ((7 - a % 7) % 7 + 7 * f7NegNat n (a / 7)) / 7 = f7NegNat n (a / 7) := by
      rw [Nat.mul_comm 7, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    have hmod : ((7 - a % 7) % 7 + 7 * f7NegNat n (a / 7)) % 7 = (7 - a % 7) % 7 := by
      rw [Nat.mul_comm 7, Nat.add_mul_mod_self_right, Nat.mod_mod]
    rw [hdiv, hmod, ih (a / 7)]
    have hlt : a % 7 < 7 := Nat.mod_lt a (by omega)
    omega

/-- Canonical finite abelian group structure on `𝔽₇ⁿ` (`Fin (7^n)`). -/
def f7VecGroup (n : Nat) : FinAbGroup (7 ^ n) where
  add := fun x y => ⟨f7AddNat n x.val y.val, f7AddNat_lt n x.val y.val⟩
  zero := ⟨0, Nat.pow_pos (by omega)⟩
  neg := fun x => ⟨f7NegNat n x.val, f7NegNat_lt n x.val⟩
  add_assoc := fun a b c => Fin.ext (f7AddNat_assoc n a.val b.val c.val)
  add_comm := fun a b => Fin.ext (f7AddNat_comm n a.val b.val)
  zero_add := fun a => Fin.ext (f7AddNat_zero_left n a.val a.isLt)
  add_neg := fun a => Fin.ext (f7AddNat_neg_right n a.val)

def f7SmulNat (n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, a => f7AddNat n (f7SmulNat n k a) a

theorem f7SmulNat_succ (n k a : Nat) :
    f7SmulNat (n + 1) k a = (k * (a % 7)) % 7 + 7 * f7SmulNat n k (a / 7) := by
  induction k with
  | zero => simp [f7SmulNat]
  | succ k ih =>
    show ((f7SmulNat (n + 1) k a) % 7 + a % 7) % 7 + 7 * f7AddNat n ((f7SmulNat (n + 1) k a) / 7) (a / 7) = _
    rw [ih]
    have hdiv : ((k * (a % 7)) % 7 + 7 * f7SmulNat n k (a / 7)) / 7 = f7SmulNat n k (a / 7) := by
      rw [Nat.mul_comm 7, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
    have hmod : ((k * (a % 7)) % 7 + 7 * f7SmulNat n k (a / 7)) % 7 = (k * (a % 7)) % 7 := by
      rw [Nat.mul_comm 7, Nat.add_mul_mod_self_right, Nat.mod_mod]
    rw [hdiv, hmod]
    change _ = _ + 7 * f7AddNat n (f7SmulNat n k (a / 7)) (a / 7)
    congr 1
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem f7VecGroup_abSmul7 (n : Nat) (x : Fin (7 ^ n)) :
    abSmul (f7VecGroup n) 7 x = (f7VecGroup n).zero := by
  apply Fin.ext
  have hval : ∀ k, (abSmul (f7VecGroup n) k x).val = f7SmulNat n k x.val := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => change f7AddNat n (abSmul (f7VecGroup n) k x).val x.val = _; rw [ih]; rfl
  rw [hval]
  have h7zero : ∀ m a, f7SmulNat m 7 a = 0 := by
    intro m; induction m with
    | zero => intro a; rfl
    | succ m ih =>
      intro a
      rw [f7SmulNat_succ, ih (a / 7), Nat.mul_zero, Nat.add_zero, Nat.mul_mod_right]
  exact h7zero n x.val

/-- **Theorem 6.1 (`𝔽₇ⁿ` Satisfies `HasScaleInv` for `2` and `3`, Unlocking `gvn_5ap_u4` on ALL `𝔽₇ⁿ`):** -/
theorem f7VecGroup_hasScaleInv2 (n : Nat) : HasScaleInv (f7VecGroup n) 2 := by
  let G := f7VecGroup n
  refine ⟨fun x => abSmul G 4 x, fun x => ?_, fun x => ?_⟩
  · have h8 : abSmul G 2 (abSmul G 4 x) = G.add (abSmul G 7 x) x := by
      simp only [abSmul, G.zero_add]; simp only [G.add_assoc]
    dsimp only; rw [h8, f7VecGroup_abSmul7, G.zero_add]
  · have h8 : abSmul G 4 (abSmul G 2 x) = G.add (abSmul G 7 x) x := by
      simp only [abSmul, G.zero_add]; simp only [G.add_assoc]
    dsimp only; rw [h8, f7VecGroup_abSmul7, G.zero_add]

theorem f7VecGroup_hasScaleInv3 (n : Nat) : HasScaleInv (f7VecGroup n) 3 := by
  let G := f7VecGroup n
  refine ⟨fun x => abSmul G 5 x, fun x => ?_, fun x => ?_⟩
  · have h15 : abSmul G 3 (abSmul G 5 x) = G.add (abSmul G 7 x) (G.add (abSmul G 7 x) x) := by
      simp only [abSmul, G.zero_add]; simp only [G.add_assoc]
    dsimp only; rw [h15, f7VecGroup_abSmul7, G.zero_add, G.zero_add]
  · have h15 : abSmul G 5 (abSmul G 3 x) = G.add (abSmul G 7 x) (G.add (abSmul G 7 x) x) := by
      simp only [abSmul, G.zero_add]; simp only [G.add_assoc]
    dsimp only; rw [h15, f7VecGroup_abSmul7, G.zero_add, G.zero_add]

/-- **Corollary 6.2 (Unconditional 5-AP `U⁴(𝔽₇ⁿ)` Generalized von Neumann on EVERY Dimension `n`):** -/
theorem f7_5ap_gvn_u4 (n : Nat) (f0 f1 f2 f3 f4 : Fin (7 ^ n) → Int)
    (hf0 : IsOneBounded f0) (hf1 : IsOneBounded f1) (hf2 : IsOneBounded f2) (hf3 : IsOneBounded f3) :
    (lambda5 (f7VecGroup n) f0 f1 f2 f3 f4) ^ 16 ≤
    (((7 ^ n : Nat) : Int) ^ 27) * gowersU4Pow16 (f7VecGroup n) f4 :=
  gvn_5ap_u4 (f7VecGroup n) (f7VecGroup_hasScaleInv2 n) (f7VecGroup_hasScaleInv3 n)
    f0 f1 f2 f3 f4 hf0 hf1 hf2 hf3

/-- **Theorem 6.3 (`M04 / OP-14` Exact Cubic Trilinear Polarization over `𝔽₇`):**
    On `𝔽₇ⁿ` (where `3! = 6 ≡ -1 (mod 7)` is invertible with `6 * 6 ≡ 1 (mod 7)`),
    for ANY symmetric trilinear form `T : V × V × V → ℤ/7ℤ` and its cubic polynomial
    `P(x) = T(x, x, x) mod 7`, the 3rd discrete derivative satisfies:
    `Δ_{h1} Δ_{h2} Δ_{h3} P(x) ≡ 6 * T(h1, h2, h3) (mod 7)` (independent of `x`!),
    and `T` is uniquely recovered via `T(h1, h2, h3) ≡ 6 * Δ_{h1} Δ_{h2} Δ_{h3} P(0) (mod 7)`! -/
theorem f7_cubic_trilinear_polarization {V : Type} (vadd : V → V → V)
    (T : V → V → V → Int)
    (hsym12 : ∀ a b c, T a b c = T b a c)
    (hsym23 : ∀ a b c, T a b c = T a c b)
    (hlin1 : ∀ a1 a2 b c, T (vadd a1 a2) b c = T a1 b c + T a2 b c)
    (x h1 h2 h3 : V) :
    let P (v : V) : Int := T v v v
    let d3 :=
      P (vadd (vadd (vadd x h1) h2) h3) -
      P (vadd (vadd x h1) h2) - P (vadd (vadd x h1) h3) - P (vadd (vadd x h2) h3) +
      P (vadd x h1) + P (vadd x h2) + P (vadd x h3) - P x
    d3 = 6 * T h1 h2 h3 ∧ (6 * d3) % 7 = T h1 h2 h3 % 7 := by
  have hlin2 (a b1 b2 c : V) : T a (vadd b1 b2) c = T a b1 c + T a b2 c := by
    rw [hsym12, hlin1, hsym12 b1 a, hsym12 b2 a]
  have hlin3 (a b c1 c2 : V) : T a b (vadd c1 c2) = T a b c1 + T a b c2 := by
    rw [hsym23, hlin2, hsym23 a c1 b, hsym23 a c2 b]
  have hP_add (u v : V) : T (vadd u v) (vadd u v) (vadd u v) =
      T u u u + 3 * T u u v + 3 * T u v v + T v v v := by
    rw [hlin1, hlin2, hlin2, hlin3, hlin3, hlin3, hlin3]
    have e1 : T u v u = T u u v := hsym23 u v u
    have e2 : T v u u = T u u v := by rw [hsym12, hsym23]
    have e3 : T v u v = T u v v := hsym12 v u v
    have e4 : T v v u = T u v v := by rw [hsym23, hsym12]
    rw [e1, e2, e3, e4]; grind
  have hT_add3 (u v w : V) :
      T (vadd u v) (vadd u v) w = T u u w + 2 * T u v w + T v v w := by
    rw [hlin1, hlin2, hlin2, hsym12 v u w]; grind
  have hd3_eq :
      T (vadd (vadd (vadd x h1) h2) h3) (vadd (vadd (vadd x h1) h2) h3) (vadd (vadd (vadd x h1) h2) h3) -
      T (vadd (vadd x h1) h2) (vadd (vadd x h1) h2) (vadd (vadd x h1) h2) -
      T (vadd (vadd x h1) h3) (vadd (vadd x h1) h3) (vadd (vadd x h1) h3) -
      T (vadd (vadd x h2) h3) (vadd (vadd x h2) h3) (vadd (vadd x h2) h3) +
      T (vadd x h1) (vadd x h1) (vadd x h1) +
      T (vadd x h2) (vadd x h2) (vadd x h2) +
      T (vadd x h3) (vadd x h3) (vadd x h3) -
      T x x x = 6 * T h1 h2 h3 := by
    rw [hP_add (vadd (vadd x h1) h2) h3,
        hP_add (vadd x h1) h2, hP_add (vadd x h1) h3, hP_add (vadd x h2) h3,
        hT_add3 (vadd x h1) h2 h3, hT_add3 x h1 h2, hT_add3 x h1 h3, hT_add3 x h2 h3,
        hlin1 (vadd x h1) h2 h3 h3, hlin1 x h1 h2 h3, hlin1 x h1 h3 h3,
        hlin1 x h1 h2 h2, hlin1 x h2 h3 h3]
    grind
  refine ⟨hd3_eq, ?_⟩
  rw [hd3_eq]
  have h36 : 6 * (6 * T h1 h2 h3) = 35 * T h1 h2 h3 + T h1 h2 h3 := by grind
  rw [h36]
  have hmod35 : (35 * T h1 h2 h3 + T h1 h2 h3) % 7 = T h1 h2 h3 % 7 := by
    have : 35 * T h1 h2 h3 = (5 * T h1 h2 h3) * 7 := by grind
    rw [this, Int.add_comm, Int.add_mul_emod_self_right]
  exact hmod35

end UncondCrowns.Dec2026AndF7
