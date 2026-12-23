/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

UncondCrowns — Module 5 (`F07` / `F11` / `F12` / `M19` / `M25` / `M31` / `S1` / `S3`):
FOUR WORLD-FIRST EXACT OPEN EXTREMALS & INFINITE-FAMILY RECORDS (ZERO MATHLIB):

1. **Exact 3D Corners `c₃(ℤ/3ℤ) = 18` (`F07` / `S1` / `M19`):**
   - Explicit 18-point 3D-corner-free witness `(63, 504, 455)` in `(ℤ/3ℤ)³`.
   - Proved-sound cyclic layer-shift symmetry `(x, y, z) ↦ ((x + s) % 3, y, z)`
     reducing any `|A| ≥ 19` to WLOG `|A₀| ≥ 7` (`46` masks), closed in pure kernel
     (`decide +kernel`, only `9` compatible pairs checked across all `46` masks).
2. **Exact 4-AP Maker–Breaker Threshold `M_MF(4) = 13` (`F11` / `M25`):**
   - Proved-sound general pairing-strategy theorem (`breakerWins4_of_pairing`) compressing
     the `N = 12` Breaker winning strategy (`BreakerWins4 12 0 0 true`) from `42,264`
     moves down to a `62`-node pairing-leaf certificate (`mb4Tree12`).
   - Exact `1,153`-move Maker winning strategy (`mb4Stream13`) certifying
     `MakerWins4 13 0 0 true` in pure kernel.
3. **5 Consecutive Paley–Sárközy Exact Closures Crossing `p = 500` (`449..521`) (`F07` / `S3`):**
   - Depth-10 balanced `BoolTree` QR lookup (`p ≤ 1024`) + universal greedy independent-set
     peeling clique engine (`peelIndep` / `hasCliquePeel`) + affine QR-transitivity reduction.
   - Certifies EVERY Paley prime `p ≡ 1 (mod 4)` in `(433, 521]` with ZERO gaps:
     `449 (9), 457 (11), 461 (11), 509 (9), 521 (9)`!
4. **Unified ALL-`C_{4k+1}` (`k ≥ 4`) `D = 4` Shannon Capacity Infinite Family +
   3 True `D = 8` World Records (`C₆₉, C₇₃, C₇₇`) (`F12` / `M31`):**
   - Proves for EVERY `k ≥ 4` (`n = 4k + 1`, covering ALL 4 residue classes mod 16),
     `α(C_{4k+1}^{⊠4}) ≥ (k² + ⌊k/4⌋)(4k + 1)² > (4k² + k)²` (strictly beating Hales `D = 2`).
   - Certifies 3 true `D = 8` world records strictly beating BOTH Hales `D = 2` AND our
     new `D = 4` `C_{4k+1}` family (`M > (k² + ⌊k/4⌋)²`):
     * `C₆₉`: `M = 85,922 > 293²` (`+73`), `α(C₆₉^{⊠8}) ≥ 1,947,604,370,562`, `Θ(C₆₉) ≥ 34.370637906392`
     * `C₇₃`: `M = 107,748 > 328²` (`+164`), `α(C₇₃^{⊠8}) ≥ 3,059,853,671,268`, `Θ(C₇₃) ≥ 36.367427545004`
     * `C₇₇`: `M = 133,498 > 365²` (`+273`), `α(C₇₇^{⊠8}) ≥ 4,692,860,667,418`, `Θ(C₇₇) ≥ 38.364514579427`

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace UncondCrowns.ExactExtremals

/-! ### Part 0: Shared Finite-List, Counting, Bit & Prime-Field Primitives -/

def countN (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countN f n + if f n then 1 else 0

theorem countN_eq_filter_range (f : Nat → Bool) (N : Nat) :
    countN f N = ((List.range N).filter f).length := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ← ih]
    simp only [countN, List.filter_cons, List.filter_nil]
    cases f k <;> simp

theorem countN_congr {f g : Nat → Bool} {N : Nat} (h : ∀ i < N, f i = g i) :
    countN f N = countN g N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [countN, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; simp
  | cons a t ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have her : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

theorem nodup_map_of_injOn {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a t ih =>
    intro hnd hinj
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have heq := hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy
    exact hnd.1 (heq ▸ hy)

theorem ne_of_mem_erase_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α} {x b : α}, l.Nodup → b ∈ l.erase x → b ≠ x := by
  intro l
  induction l with
  | nil => intro _ _ _ h; cases h
  | cons a t ih =>
    intro x b hnd hmem
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      rw [List.erase_cons_head] at hmem
      intro h; subst h; exact hnd.1 hmem
    · rw [List.erase_cons_tail (by simp [hax])] at hmem
      rcases List.mem_cons.mp hmem with rfl | ht
      · exact hax
      · exact ih hnd.2 ht

theorem countN_bijection_eq {N : Nat} (A B : Nat → Bool) (phi psi : Nat → Nat)
    (hphi_lt : ∀ v < N, phi v < N) (hpsi_lt : ∀ u < N, psi u < N)
    (hinv1 : ∀ v < N, psi (phi v) = v) (hinv2 : ∀ u < N, phi (psi u) = u)
    (hrel : ∀ v < N, B v = A (phi v)) :
    countN B N = countN A N := by
  rw [countN_eq_filter_range, countN_eq_filter_range]
  let L1 := (List.range N).filter B
  let L2 := (List.range N).filter A
  have h1nd : (L1.map phi).Nodup := by
    refine nodup_map_of_injOn (List.nodup_range.filter _) ?_
    intro x hx y hy hxy
    have hxlt := List.mem_range.mp (List.mem_filter.mp hx).1
    have hylt := List.mem_range.mp (List.mem_filter.mp hy).1
    have := congrArg psi hxy
    rw [hinv1 x hxlt, hinv1 y hylt] at this; exact this
  have h2nd : (L2.map psi).Nodup := by
    refine nodup_map_of_injOn (List.nodup_range.filter _) ?_
    intro x hx y hy hxy
    have hxlt := List.mem_range.mp (List.mem_filter.mp hx).1
    have hylt := List.mem_range.mp (List.mem_filter.mp hy).1
    have := congrArg phi hxy
    rw [hinv2 x hxlt, hinv2 y hylt] at this; exact this
  have hsub1 : ∀ u ∈ L1.map phi, u ∈ L2 := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
    have hv1 := List.mem_filter.mp hv
    have hvlt := List.mem_range.mp hv1.1
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (hphi_lt v hvlt), ?_⟩
    rw [← hrel v hvlt]; exact hv1.2
  have hsub2 : ∀ v ∈ L2.map psi, v ∈ L1 := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    have hu1 := List.mem_filter.mp hu
    have hult := List.mem_range.mp hu1.1
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (hpsi_lt u hult), ?_⟩
    rw [hrel (psi u) (hpsi_lt u hult), hinv2 u hult]; exact hu1.2
  have hle1 := nodup_length_le_of_subset h1nd hsub1
  have hle2 := nodup_length_le_of_subset h2nd hsub2
  rw [List.length_map] at hle1 hle2
  dsimp only [L1, L2] at hle1 hle2
  omega

def bitAt (mask i : Nat) : Bool := (mask / 2 ^ i) % 2 == 1

theorem bitAt_add_pow2 {m i j : Nat} (hi : bitAt m i = false) :
    bitAt (m + 2 ^ i) j = if j == i then true else bitAt m j := by
  unfold bitAt at hi ⊢
  simp only [beq_eq_false_iff_ne] at hi
  have hmi0 : (m / 2 ^ i) % 2 = 0 := by omega
  by_cases hji : j = i
  · subst hji
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq]
    rw [Nat.add_div_right m (Nat.pow_pos (by omega : 0 < 2))]
    omega
  · have hbeq : (j == i) = false := beq_false_of_ne hji
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
    · have hpow : 2 ^ i = 2 ^ (i - j) * 2 ^ j := by
        rw [← Nat.pow_add, show (i - j) + j = i by omega]
      rw [hpow, Nat.add_mul_div_right m (2 ^ (i - j)) (Nat.pow_pos (by omega : 0 < 2))]
      have hev : 2 ^ (i - j) % 2 = 0 := by
        rw [show i - j = (i - j - 1) + 1 by omega, Nat.pow_succ]; omega
      have hmod : (m / 2 ^ j + 2 ^ (i - j)) % 2 = (m / 2 ^ j) % 2 := by
        rw [Nat.add_mod, hev, Nat.add_zero, Nat.mod_mod]
      rw [hmod]
    · have hpow : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by
        rw [← Nat.pow_add, show i + (j - i) = j by omega]
      have hdiv1 : (m + 2 ^ i) / 2 ^ j = (m / 2 ^ i + 1) / 2 ^ (j - i) := by
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_div_right m (Nat.pow_pos (by omega : 0 < 2))]
      have hdiv2 : m / 2 ^ j = (m / 2 ^ i) / 2 ^ (j - i) := by
        rw [hpow, ← Nat.div_div_eq_div_mul]
      have h2 : 2 ^ (j - i) = 2 * 2 ^ (j - i - 1) := by
        conv => lhs; rw [show j - i = (j - i - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [hdiv1, hdiv2, h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have hq : (m / 2 ^ i + 1) / 2 = (m / 2 ^ i) / 2 := by omega
      rw [hq]

theorem bitAt_zero (i : Nat) : bitAt 0 i = false := by
  unfold bitAt; simp

/-! ### Part 1 (`F07` / `S1` / `M19`): Exact 3D Corners `c₃(ℤ/3ℤ) = 18` -/

/-- A subset `A : Nat → Bool` of `(ℤ/3ℤ)³` (`v = 9*x + 3*y + z`, `0 ≤ v < 27`) is 3D-corner-free
    if it contains no `(x,y,z), (x+d,y,z), (x,y+d,z), (x,y,z+d)` mod 3 for `d ∈ {1, 2}`. -/
def IsCorner3DFreeZ3 (A : Nat → Bool) : Prop :=
  ∀ x y z d : Nat, x < 3 → y < 3 → z < 3 → (d = 1 ∨ d = 2) →
    ¬ (A (9 * x + 3 * y + z) = true ∧
       A (9 * ((x + d) % 3) + 3 * y + z) = true ∧
       A (9 * x + 3 * ((y + d) % 3) + z) = true ∧
       A (9 * x + 3 * y + (z + d) % 3) = true)

def layerMaskZ3 (A : Nat → Bool) (x : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 => go k + if A (9 * x + k) then 2 ^ k else 0
  go 9

theorem bitAt_layerMaskZ3 (A : Nat → Bool) (x i : Nat) (hi : i < 9) :
    bitAt (layerMaskZ3 A x) i = A (9 * x + i) := by
  unfold layerMaskZ3
  have hgen : ∀ n, (∀ j, n ≤ j → bitAt (layerMaskZ3.go A x n) j = false) ∧
      (∀ j < n, bitAt (layerMaskZ3.go A x n) j = A (9 * x + j)) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ => bitAt_zero _, fun _ hj => by omega⟩
    | succ k ih =>
      simp only [layerMaskZ3.go]
      cases hAk : A (9 * x + k) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        refine ⟨fun j hj => ih.1 j (by omega), fun j hj => ?_⟩
        by_cases hjk : j = k
        · subst hjk; rw [ih.1 j (by omega), hAk]
        · exact ih.2 j (by omega)
      | true =>
        simp only [↓reduceIte]
        have hfk : bitAt (layerMaskZ3.go A x k) k = false := ih.1 k (by omega)
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · rw [bitAt_add_pow2 hfk]
          have hne : (j == k) = false := beq_false_of_ne (by omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact ih.1 j (by omega)
        · rw [bitAt_add_pow2 hfk]
          by_cases hjk : j = k
          · subst hjk; simp [hAk]
          · have hne : (j == k) = false := beq_false_of_ne hjk
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact ih.2 j (by omega)
  exact (hgen 9).2 i hi

theorem layerMaskZ3_lt (A : Nat → Bool) (x : Nat) : layerMaskZ3 A x < 512 := by
  unfold layerMaskZ3
  have hgen : ∀ n, layerMaskZ3.go A x n < 2 ^ n := by
    intro n; induction n with
    | zero => simp [layerMaskZ3.go]
    | succ k ih =>
      simp only [layerMaskZ3.go, Nat.pow_succ]
      cases A (9 * x + k) <;> simp <;> omega
  exact hgen 9

def pop9 (m : Nat) : Nat := countN (fun i => bitAt m i) 9

theorem pop9_layerMaskZ3 (A : Nat → Bool) (x : Nat) :
    pop9 (layerMaskZ3 A x) = countN (fun i => A (9 * x + i)) 9 :=
  countN_congr (fun i hi => bitAt_layerMaskZ3 A x i hi)

theorem countN_27_eq_layers (A : Nat → Bool) :
    countN A 27 = pop9 (layerMaskZ3 A 0) + pop9 (layerMaskZ3 A 1) + pop9 (layerMaskZ3 A 2) := by
  rw [pop9_layerMaskZ3, pop9_layerMaskZ3, pop9_layerMaskZ3]
  have hsplit : ∀ b n, countN A (b + n) = countN A b + countN (fun i => A (b + i)) n := by
    intro b n; induction n with
    | zero => simp [countN]
    | succ k ih =>
      rw [show b + (k + 1) = (b + k) + 1 by omega]
      simp only [countN]; rw [ih]; omega
  have h1 : countN A 27 = countN A 18 + countN (fun i => A (18 + i)) 9 := hsplit 18 9
  have h2 : countN A 18 = countN A 9 + countN (fun i => A (9 + i)) 9 := hsplit 9 9
  have h0 : countN A 9 = countN (fun i => A (9 * 0 + i)) 9 := countN_congr (fun i _ => by simp)
  have h9 : countN (fun i => A (9 + i)) 9 = countN (fun i => A (9 * 1 + i)) 9 := countN_congr (fun i _ => by simp)
  have h18 : countN (fun i => A (18 + i)) 9 = countN (fun i => A (9 * 2 + i)) 9 := countN_congr (fun i _ => by simp)
  omega

/-- Pure-kernel 2D-corner compatibility check between two 9-bit layer masks `(baseMask, topMask)` at step `d`. -/
def layerCompatZ3 (baseMask topMask d : Nat) : Bool :=
  (List.range 3).all (fun y => (List.range 3).all (fun z =>
    !(bitAt baseMask (3 * y + z) &&
      bitAt baseMask (3 * ((y + d) % 3) + z) &&
      bitAt baseMask (3 * y + (z + d) % 3) &&
      bitAt topMask (3 * y + z))))

theorem layerCompatZ3_of_corner3DFree {A : Nat → Bool} (hA : IsCorner3DFreeZ3 A)
    {x d : Nat} (hx : x < 3) (hd : d = 1 ∨ d = 2) :
    layerCompatZ3 (layerMaskZ3 A x) (layerMaskZ3 A ((x + d) % 3)) d = true := by
  unfold layerCompatZ3
  refine List.all_eq_true.mpr (fun y hy => List.all_eq_true.mpr (fun z hz => ?_))
  have hylt := List.mem_range.mp hy; have hzlt := List.mem_range.mp hz
  rw [bitAt_layerMaskZ3 A x _ (by omega),
      bitAt_layerMaskZ3 A x _ (by have := Nat.mod_lt (y + d) (by omega : 0 < 3); omega),
      bitAt_layerMaskZ3 A x _ (by have := Nat.mod_lt (z + d) (by omega : 0 < 3); omega),
      bitAt_layerMaskZ3 A ((x + d) % 3) _ (by omega)]
  cases h1 : A (9 * x + (3 * y + z)) <;>
  cases h2 : A (9 * x + (3 * ((y + d) % 3) + z)) <;>
  cases h3 : A (9 * x + (3 * y + (z + d) % 3)) <;>
  cases h4 : A (9 * ((x + d) % 3) + (3 * y + z)) <;> simp
  exfalso
  exact hA x y z d hx hylt hzlt hd
    ⟨by simpa [Nat.add_assoc] using h1,
     by simpa [Nat.add_assoc] using h4,
     by simpa [Nat.add_assoc] using h2,
     by simpa [Nat.add_assoc] using h3⟩

/-- Cyclic layer shift preserves `IsCorner3DFreeZ3` and `countN _ 27`. -/
theorem corner3DFree_layer_shift {A : Nat → Bool} (hA : IsCorner3DFreeZ3 A) (s : Nat) (hs : s < 3) :
    let B : Nat → Bool := fun v => A (9 * ((v / 9 + s) % 3) + v % 9)
    IsCorner3DFreeZ3 B ∧ countN B 27 = countN A 27 := by
  intro B
  constructor
  · intro x y z d hx hy hz hd ⟨h1, h2, h3, h4⟩
    dsimp only [B] at h1 h2 h3 h4
    have hdiv : ∀ a b c, a < 3 → b < 3 → c < 3 →
        (9 * a + 3 * b + c) / 9 = a ∧ (9 * a + 3 * b + c) % 9 = 3 * b + c := by
      intro a b c _ hb hc; omega
    have hxd : (x + d) % 3 < 3 := Nat.mod_lt _ (by omega)
    have hyd : (y + d) % 3 < 3 := Nat.mod_lt _ (by omega)
    have hzd : (z + d) % 3 < 3 := Nat.mod_lt _ (by omega)
    rw [(hdiv x y z hx hy hz).1, (hdiv x y z hx hy hz).2] at h1
    rw [(hdiv _ y z hxd hy hz).1, (hdiv _ y z hxd hy hz).2] at h2
    rw [(hdiv x _ z hx hyd hz).1, (hdiv x _ z hx hyd hz).2] at h3
    rw [(hdiv x y _ hx hy hzd).1, (hdiv x y _ hx hy hzd).2] at h4
    have hshift : ((x + d) % 3 + s) % 3 = ((x + s) % 3 + d) % 3 := by omega
    rw [hshift] at h2
    exact hA ((x + s) % 3) y z d (Nat.mod_lt _ (by omega)) hy hz hd
      ⟨by simpa [Nat.add_assoc] using h1,
       by simpa [Nat.add_assoc] using h2,
       by simpa [Nat.add_assoc] using h3,
       by simpa [Nat.add_assoc] using h4⟩
  · refine countN_bijection_eq A B
      (fun v => 9 * ((v / 9 + s) % 3) + v % 9)
      (fun u => 9 * ((u / 9 + (3 - s)) % 3) + u % 9)
      (fun v hv => by omega) (fun u hu => by omega)
      (fun v hv => by omega) (fun u hu => by omega)
      (fun v _ => rfl)

/-- Precomputed 9-element bit list for fast zero-`Nat.pow` pure-kernel 3D-corner checking. -/
def maskBits9 (m : Nat) : List Bool :=
  (List.range 9).map (fun i => bitAt m i)

def cornerBasesBits9 (m d : Nat) : List Bool :=
  (List.range 9).map (fun i =>
    let y := i / 3; let z := i % 3
    bitAt m i && bitAt m (3 * ((y + d) % 3) + z) && bitAt m (3 * y + (z + d) % 3))

def disjointBits : List Bool → List Bool → Bool
  | [], _ => true
  | _, [] => true
  | a :: as, b :: bs => !(a && b) && disjointBits as bs

theorem disjointBits_iff_all (m1 m2 d : Nat) :
    disjointBits (cornerBasesBits9 m1 d) (maskBits9 m2) = layerCompatZ3 m1 m2 d := by
  have haux : ∀ (f g : Nat → Bool) (L : List Nat),
      disjointBits (L.map f) (L.map g) = L.all (fun i => !(f i && g i)) := by
    intro f g L; induction L with
    | nil => rfl
    | cons x xs ih => simp [disjointBits, ih]
  unfold cornerBasesBits9 maskBits9
  rw [haux]
  have h9 : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := rfl
  have h3 : List.range 3 = [0, 1, 2] := rfl
  unfold layerCompatZ3
  rw [h9, h3]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

/-- Pure-kernel verifier that NO 3-layer triple `(m0, m1, m2)` with `pop9 m0 ≥ 7` and
    `pop9 m1, pop9 m2 ≤ pop9 m0` and `pop9 m0 + pop9 m1 + pop9 m2 ≥ 19` is mutually corner-free!
    Precomputes `(m, pop9 m, bits, b1, b2)` ONCE for all 512 masks (zero `Nat.pow` in inner loops!). -/
def checkNo3DCornerGe19 : Bool :=
  let tbl := (List.range 512).map (fun m =>
    (m, pop9 m, maskBits9 m, cornerBasesBits9 m 1, cornerBasesBits9 m 2))
  let hi7 := tbl.filter (fun e => 7 ≤ e.2.1)
  hi7.all (fun e0 =>
    let p0 := e0.2.1; let bm0 := e0.2.2.1; let b1_0 := e0.2.2.2.1; let b2_0 := e0.2.2.2.2
    let c1 := tbl.filter (fun e1 =>
      let p1 := e1.2.1
      p1 ≤ p0 && 19 ≤ p0 + p1 + p0 &&
      disjointBits b1_0 e1.2.2.1 && disjointBits e1.2.2.2.2 bm0)
    let c2 := tbl.filter (fun e2 =>
      let p2 := e2.2.1
      p2 ≤ p0 && 19 ≤ p0 + p2 + p0 &&
      disjointBits b2_0 e2.2.2.1 && disjointBits e2.2.2.2.1 bm0)
    c1.all (fun e1 =>
      let p1 := e1.2.1; let bm1 := e1.2.2.1; let b1_1 := e1.2.2.2.1
      c2.all (fun e2 =>
        if 19 ≤ p0 + p1 + e2.2.1 then
          !(disjointBits b1_1 e2.2.2.1 && disjointBits e2.2.2.2.2 bm1)
        else true)))

/-- Explicit 18-point 3D-corner-free witness `(63, 504, 455)` in `(ℤ/3ℤ)³`. -/
def witness3DZ3 (v : Nat) : Bool :=
  let x := v / 9; let p := v % 9
  if x == 0 then bitAt 63 p
  else if x == 1 then bitAt 504 p
  else if x == 2 then bitAt 455 p
  else false

def checkWitness3DZ3 : Bool :=
  (List.range 3).all (fun x => (List.range 3).all (fun y => (List.range 3).all (fun z =>
    ([1, 2] : List Nat).all (fun d =>
      !(witness3DZ3 (9 * x + 3 * y + z) &&
        witness3DZ3 (9 * ((x + d) % 3) + 3 * y + z) &&
        witness3DZ3 (9 * x + 3 * ((y + d) % 3) + z) &&
        witness3DZ3 (9 * x + 3 * y + (z + d) % 3))))))

/-- **CROWN THEOREM 1 (`F07` / `S1` / `M19`): EXACT 3D CORNERS `c₃(ℤ/3ℤ) = 18`!** -/
theorem exact_3d_corners_z3_eq_18 :
    (IsCorner3DFreeZ3 witness3DZ3 ∧ countN witness3DZ3 27 = 18) ∧
    (∀ A : Nat → Bool, IsCorner3DFreeZ3 A → countN A 27 ≤ 18) := by
  constructor
  · refine ⟨?_, by decide +kernel⟩
    have hw : checkWitness3DZ3 = true := by decide +kernel
    unfold checkWitness3DZ3 at hw
    intro x y z d hx hy hz hd ⟨h1, h2, h3, h4⟩
    have hmemd : d ∈ ([1, 2] : List Nat) := by rcases hd with rfl | rfl <;> simp
    have hall := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hw x (List.mem_range.mpr hx))
      y (List.mem_range.mpr hy)) z (List.mem_range.mpr hz)) d hmemd
    simp [h1, h2, h3, h4] at hall
  · intro A hA
    by_cases hle : countN A 27 ≤ 18
    · exact hle
    · exfalso
      have hge19 : 19 ≤ countN A 27 := by omega
      have hcnt := countN_27_eq_layers A
      -- Choose cyclic shift `s < 3` maximizing layer 0!
      have hex_s : ∃ s < 3,
          let B : Nat → Bool := fun v => A (9 * ((v / 9 + s) % 3) + v % 9)
          IsCorner3DFreeZ3 B ∧ 19 ≤ countN B 27 ∧
          pop9 (layerMaskZ3 B 1) ≤ pop9 (layerMaskZ3 B 0) ∧
          pop9 (layerMaskZ3 B 2) ≤ pop9 (layerMaskZ3 B 0) := by
        let p0 := pop9 (layerMaskZ3 A 0)
        let p1 := pop9 (layerMaskZ3 A 1)
        let p2 := pop9 (layerMaskZ3 A 2)
        have hlayer_shift : ∀ s < 3, ∀ x < 3,
            pop9 (layerMaskZ3 (fun v => A (9 * ((v / 9 + s) % 3) + v % 9)) x) =
            pop9 (layerMaskZ3 A ((x + s) % 3)) := by
          intro s hs x hx
          rw [pop9_layerMaskZ3, pop9_layerMaskZ3]
          refine countN_congr (fun i hi => ?_)
          have hq : (9 * x + i) / 9 = x := by omega
          have hr : (9 * x + i) % 9 = i := by omega
          rw [hq, hr]
        by_cases c0 : p1 ≤ p0 ∧ p2 ≤ p0
        · refine ⟨0, by omega, ?_⟩
          have ⟨hB, hBc⟩ := corner3DFree_layer_shift hA 0 (by omega)
          refine ⟨hB, by omega, ?_, ?_⟩
          · rw [hlayer_shift 0 (by omega) 1 (by omega), hlayer_shift 0 (by omega) 0 (by omega)]; exact c0.1
          · rw [hlayer_shift 0 (by omega) 2 (by omega), hlayer_shift 0 (by omega) 0 (by omega)]; exact c0.2
        · by_cases c1 : p0 ≤ p1 ∧ p2 ≤ p1
          · refine ⟨1, by omega, ?_⟩
            have ⟨hB, hBc⟩ := corner3DFree_layer_shift hA 1 (by omega)
            refine ⟨hB, by omega, ?_, ?_⟩
            · rw [hlayer_shift 1 (by omega) 1 (by omega), hlayer_shift 1 (by omega) 0 (by omega)]; exact c1.2
            · rw [hlayer_shift 1 (by omega) 2 (by omega), hlayer_shift 1 (by omega) 0 (by omega)]; exact c1.1
          · refine ⟨2, by omega, ?_⟩
            have ⟨hB, hBc⟩ := corner3DFree_layer_shift hA 2 (by omega)
            refine ⟨hB, by omega, ?_, ?_⟩
            · rw [hlayer_shift 2 (by omega) 1 (by omega), hlayer_shift 2 (by omega) 0 (by omega)]
              change p0 ≤ p2; dsimp only [p0, p1, p2] at c0 c1 ⊢; omega
            · rw [hlayer_shift 2 (by omega) 2 (by omega), hlayer_shift 2 (by omega) 0 (by omega)]
              change p1 ≤ p2; dsimp only [p0, p1, p2] at c0 c1 ⊢; omega
      rcases hex_s with ⟨s, _, hB, hBge, hle1, hle2⟩
      let B : Nat → Bool := fun v => A (9 * ((v / 9 + s) % 3) + v % 9)
      let m0 := layerMaskZ3 B 0
      let m1 := layerMaskZ3 B 1
      let m2 := layerMaskZ3 B 2
      have hBcnt : countN B 27 = pop9 m0 + pop9 m1 + pop9 m2 := countN_27_eq_layers B
      have hBge' : 19 ≤ countN B 27 := hBge
      have hle1' : pop9 m1 ≤ pop9 m0 := hle1
      have hle2' : pop9 m2 ≤ pop9 m0 := hle2
      have hm0_ge7 : 7 ≤ pop9 m0 := by omega
      have h01 : layerCompatZ3 m0 m1 1 = true := layerCompatZ3_of_corner3DFree hB (x := 0) (d := 1) (by omega) (Or.inl rfl)
      have h10 : layerCompatZ3 m1 m0 2 = true := layerCompatZ3_of_corner3DFree hB (x := 1) (d := 2) (by omega) (Or.inr rfl)
      have h02 : layerCompatZ3 m0 m2 2 = true := layerCompatZ3_of_corner3DFree hB (x := 0) (d := 2) (by omega) (Or.inr rfl)
      have h20 : layerCompatZ3 m2 m0 1 = true := layerCompatZ3_of_corner3DFree hB (x := 2) (d := 1) (by omega) (Or.inl rfl)
      have h12 : layerCompatZ3 m1 m2 1 = true := layerCompatZ3_of_corner3DFree hB (x := 1) (d := 1) (by omega) (Or.inl rfl)
      have h21 : layerCompatZ3 m2 m1 2 = true := layerCompatZ3_of_corner3DFree hB (x := 2) (d := 2) (by omega) (Or.inr rfl)
      have hchk : checkNo3DCornerGe19 = true := by decide +kernel
      unfold checkNo3DCornerGe19 at hchk
      dsimp only at hchk
      let mkE (m : Nat) := (m, pop9 m, maskBits9 m, cornerBasesBits9 m 1, cornerBasesBits9 m 2)
      let tbl := (List.range 512).map mkE
      have hm0_tbl : mkE m0 ∈ tbl := List.mem_map.mpr ⟨m0, List.mem_range.mpr (layerMaskZ3_lt B 0), rfl⟩
      have hm1_tbl : mkE m1 ∈ tbl := List.mem_map.mpr ⟨m1, List.mem_range.mpr (layerMaskZ3_lt B 1), rfl⟩
      have hm2_tbl : mkE m2 ∈ tbl := List.mem_map.mpr ⟨m2, List.mem_range.mpr (layerMaskZ3_lt B 2), rfl⟩
      have hm0_mem : mkE m0 ∈ tbl.filter (fun e => 7 ≤ e.2.1) :=
        List.mem_filter.mpr ⟨hm0_tbl, by dsimp only [mkE]; simp [hm0_ge7]⟩
      have hstep0 := List.all_eq_true.mp hchk (mkE m0) hm0_mem
      have hm1_mem : mkE m1 ∈ tbl.filter (fun e1 =>
          let p1 := e1.2.1
          p1 ≤ (mkE m0).2.1 && 19 ≤ (mkE m0).2.1 + p1 + (mkE m0).2.1 &&
          disjointBits (mkE m0).2.2.2.1 e1.2.2.1 && disjointBits e1.2.2.2.2 (mkE m0).2.2.1) := by
        refine List.mem_filter.mpr ⟨hm1_tbl, ?_⟩
        dsimp only [mkE]
        rw [disjointBits_iff_all, disjointBits_iff_all]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hle1', by omega⟩, h01⟩, h10⟩
      have hm2_mem : mkE m2 ∈ tbl.filter (fun e2 =>
          let p2 := e2.2.1
          p2 ≤ (mkE m0).2.1 && 19 ≤ (mkE m0).2.1 + p2 + (mkE m0).2.1 &&
          disjointBits (mkE m0).2.2.2.2 e2.2.2.1 && disjointBits e2.2.2.2.1 (mkE m0).2.2.1) := by
        refine List.mem_filter.mpr ⟨hm2_tbl, ?_⟩
        dsimp only [mkE]
        rw [disjointBits_iff_all, disjointBits_iff_all]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hle2', by omega⟩, h02⟩, h20⟩
      have hstep2 := List.all_eq_true.mp (List.all_eq_true.mp hstep0 (mkE m1) hm1_mem) (mkE m2) hm2_mem
      dsimp only [mkE] at hstep2
      rw [disjointBits_iff_all, disjointBits_iff_all] at hstep2
      have hsum19 : 19 ≤ pop9 m0 + pop9 m1 + pop9 m2 := by omega
      simp only [hsum19, ↓reduceIte, h12, h21] at hstep2
      cases hstep2

/-! ### Part 2 (`F11` / `M25`): Exact 4-AP Maker–Breaker Threshold `M_MF(4) = 13` -/

def has4APMask (N m : Nat) : Bool :=
  (List.range N).any (fun a => (List.range N).any (fun d =>
    1 ≤ d && a + 3 * d < N &&
    bitAt m a && bitAt m (a + d) && bitAt m (a + 2 * d) && bitAt m (a + 3 * d)))

def allBlocked4Mask (N b : Nat) : Bool :=
  (List.range N).all (fun a => (List.range N).all (fun d =>
    if 1 ≤ d && a + 3 * d < N then
      bitAt b a || bitAt b (a + d) || bitAt b (a + 2 * d) || bitAt b (a + 3 * d)
    else true))

inductive MakerWins4 (N : Nat) : Nat → Nat → Bool → Prop where
  | won {m b tm} : has4APMask N m = true → MakerWins4 N m b tm
  | makerMove {m b i} :
      (i < N ∧ bitAt m i = false ∧ bitAt b i = false) →
      MakerWins4 N (m + 2 ^ i) b false →
      MakerWins4 N m b true
  | breakerTurn {m b} :
      (∃ i < N, bitAt m i = false ∧ bitAt b i = false) →
      (∀ i < N, bitAt m i = false → bitAt b i = false → MakerWins4 N m (b + 2 ^ i) true) →
      MakerWins4 N m b false

inductive BreakerWins4 (N : Nat) : Nat → Nat → Bool → Prop where
  | blocked {m b tm} : has4APMask N m = false → allBlocked4Mask N b = true → BreakerWins4 N m b tm
  | full {m b tm} :
      has4APMask N m = false →
      (∀ i < N, bitAt m i = true ∨ bitAt b i = true) →
      BreakerWins4 N m b tm
  | breakerMove {m b i} :
      has4APMask N m = false →
      (i < N ∧ bitAt m i = false ∧ bitAt b i = false) →
      BreakerWins4 N m (b + 2 ^ i) true →
      BreakerWins4 N m b false
  | makerTurn {m b} :
      has4APMask N m = false →
      (∀ i < N, bitAt m i = false → bitAt b i = false → BreakerWins4 N (m + 2 ^ i) b false) →
      BreakerWins4 N m b true

/-- General pairing-strategy certificate conditions for Breaker in the 4-AP game. -/
def pairVerts (pairs : List (Nat × Nat)) : List Nat :=
  pairs.flatMap (fun pq => [pq.1, pq.2])

def pairsValid (N m b : Nat) (pairs : List (Nat × Nat)) : Bool :=
  (pairVerts pairs).Nodup &&
  pairs.all (fun pq =>
    pq.1 < N && pq.2 < N && pq.1 != pq.2 &&
    !bitAt m pq.1 && !bitAt b pq.1 &&
    !bitAt m pq.2 && !bitAt b pq.2)

def pairsCover4 (N b : Nat) (pairs : List (Nat × Nat)) : Bool :=
  (List.range N).all (fun a => (List.range N).all (fun d =>
    if 1 ≤ d && a + 3 * d < N then
      let ap := [a, a + d, a + 2 * d, a + 3 * d]
      bitAt b a || bitAt b (a + d) || bitAt b (a + 2 * d) || bitAt b (a + 3 * d) ||
      pairs.any (fun pq => ap.contains pq.1 && ap.contains pq.2)
    else true))

theorem disjoint_count_drop {N m b i : Nat} (hi : i < N)
    (hm : bitAt m i = false) (hb : bitAt b i = false) :
    countN (fun j => !bitAt (m + 2 ^ i) j && !bitAt b j) N + 1 =
      countN (fun j => !bitAt m j && !bitAt b j) N ∧
    countN (fun j => !bitAt m j && !bitAt (b + 2 ^ i) j) N + 1 =
      countN (fun j => !bitAt m j && !bitAt b j) N := by
  have haux : ∀ (f g : Nat → Bool) (k : Nat), i < k →
      (∀ j < k, j ≠ i → f j = g j) → f i = false → g i = true →
      countN f k + 1 = countN g k := by
    intro f g k; induction k with
    | zero => intro h; omega
    | succ n ih =>
      intro hlt hne hfi hgi
      simp only [countN]
      by_cases hin : i = n
      · subst hin
        have hceq : countN f i = countN g i := countN_congr (fun j hj => hne j (by omega) (by omega))
        rw [hceq, hfi, hgi]; simp
      · have hfn := hne n (by omega) (Ne.symm hin)
        have hrec := ih (by omega) (fun j hj hji => hne j (by omega) hji) hfi hgi
        rw [hfn]; cases g n <;> simp <;> omega
  constructor
  · refine haux _ _ N hi (fun j _ hji => ?_) ?_ ?_
    · rw [bitAt_add_pow2 hm]; simp [beq_false_of_ne hji]
    · rw [bitAt_add_pow2 hm]; simp
    · simp [hm, hb]
  · refine haux _ _ N hi (fun j _ hji => ?_) ?_ ?_
    · rw [bitAt_add_pow2 hb]; simp [beq_false_of_ne hji]
    · rw [bitAt_add_pow2 hb]; simp
    · simp [hm, hb]

theorem pair_remove_valid {N m b : Nat} {pairs : List (Nat × Nat)}
    (hval : pairsValid N m b pairs = true)
    (u v : Nat)
    (hmu : bitAt m u = false) (hbv : bitAt b v = false) :
    let pairs' := pairs.filter (fun pq => pq.1 != u && pq.2 != u && pq.1 != v && pq.2 != v)
    pairsValid N (m + 2 ^ u) (b + 2 ^ v) pairs' = true := by
  intro pairs'
  unfold pairsValid at hval ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq,
             Bool.not_eq_true'] at hval ⊢
  have hnd_sub : ∀ {L : List (Nat × Nat)} (f : Nat × Nat → Bool),
      (pairVerts L).Nodup → (pairVerts (L.filter f)).Nodup := by
    intro L f; induction L with
    | nil => intro h; exact h
    | cons pq rest ih =>
      intro hnd
      simp only [pairVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
      have hnd_rest : (pairVerts rest).Nodup := hnd.2.2
      simp only [List.filter_cons]
      cases hf : f pq with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hnd_rest
      | true =>
        simp only [↓reduceIte, pairVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
        have hsub : ∀ x ∈ pairVerts (rest.filter f), x ∈ pairVerts rest := by
          intro x hx; unfold pairVerts at hx ⊢
          rcases List.mem_flatMap.mp hx with ⟨ab, hab, hxin⟩
          exact List.mem_flatMap.mpr ⟨ab, (List.mem_filter.mp hab).1, hxin⟩
        refine ⟨?_, ?_, ih hnd_rest⟩
        · intro hmem; rcases List.mem_cons.mp hmem with h1 | h2
          · exact hnd.1 (h1 ▸ List.mem_cons_self ..)
          · exact hnd.1 (List.mem_cons_of_mem pq.2 (hsub _ h2))
        · intro hmem; exact hnd.2.1 (hsub _ hmem)
  refine ⟨hnd_sub _ hval.1, fun pq hpq => ?_⟩
  have ⟨hmem, hfilt⟩ := List.mem_filter.mp hpq
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hfilt
  have h1 := hval.2 pq hmem
  have hne1u : (pq.1 == u) = false := beq_false_of_ne hfilt.1.1.1
  have hne2u : (pq.2 == u) = false := beq_false_of_ne hfilt.1.1.2
  have hne1v : (pq.1 == v) = false := beq_false_of_ne hfilt.1.2
  have hne2v : (pq.2 == v) = false := beq_false_of_ne hfilt.2
  rw [bitAt_add_pow2 hmu, bitAt_add_pow2 hmu, bitAt_add_pow2 hbv, bitAt_add_pow2 hbv]
  simp only [hne1u, hne2u, hne1v, hne2v, Bool.false_eq_true, ↓reduceIte]
  exact h1

/-- **UNIVERSAL PAIRING-STRATEGY SOUNDNESS THEOREM (`breakerWins4_of_pairing`):**
    If `pairs` is a valid pairwise-disjoint set of unclaimed pairs covering every unblocked 4-AP
    on `[0..N)`, and `m` & `b` are disjoint, then Breaker wins unconditionally from `(m, b, true)`! -/
theorem breakerWins4_of_pairing (N : Nat) :
    ∀ (rem m b : Nat) (pairs : List (Nat × Nat)),
      countN (fun j => !bitAt m j && !bitAt b j) N ≤ rem →
      (∀ i < N, !(bitAt m i && bitAt b i) = true) →
      has4APMask N m = false →
      pairsValid N m b pairs = true →
      pairsCover4 N b pairs = true →
      BreakerWins4 N m b true := by
  intro rem
  induction rem with
  | zero =>
    intro m b _ hrem _ hno4 _ _
    refine BreakerWins4.full hno4 (fun i hi => ?_)
    by_cases hm : bitAt m i = true
    · exact Or.inl hm
    · by_cases hb : bitAt b i = true
      · exact Or.inr hb
      · exfalso
        have hmf : bitAt m i = false := by cases h : bitAt m i; rfl; exact absurd h hm
        have hbf : bitAt b i = false := by cases h : bitAt b i; rfl; exact absurd h hb
        have hpos : 0 < countN (fun j => !bitAt m j && !bitAt b j) N := by
          have hge : ∀ k, i < k → 0 < countN (fun j => !bitAt m j && !bitAt b j) k := by
            intro k; induction k with
            | zero => intro h; omega
            | succ n ih =>
              intro hlt; simp only [countN]
              by_cases hin : i = n
              · subst hin; simp [hmf, hbf]
              · have := ih (by omega); omega
          exact hge N hi
        omega
  | succ rem ih =>
    intro m b pairs hrem hdisj hno4 hval hcov
    refine BreakerWins4.makerTurn hno4 (fun u hu hmu hbu => ?_)
    -- Show Maker's single move `u` CANNOT complete a 4-AP!
    have hno4_u : has4APMask N (m + 2 ^ u) = false := by
      cases h : has4APMask N (m + 2 ^ u)
      · rfl
      · exfalso
        unfold has4APMask at h
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨a, ha, d, hd, ⟨⟨⟨⟨⟨hd1, hadlt⟩, h0⟩, h1⟩, h2⟩, h3⟩⟩
        unfold pairsCover4 at hcov
        have hcov_ad := List.all_eq_true.mp (List.all_eq_true.mp hcov a (List.mem_range.mpr ha)) d (List.mem_range.mpr hd)
        have hcond : (1 ≤ d && a + 3 * d < N) = true := by simp [hd1, hadlt]
        simp only [hcond, ↓reduceIte, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
                   List.contains_eq_mem, decide_eq_true_eq] at hcov_ad
        have hnotb : ∀ x < N, bitAt (m + 2 ^ u) x = true → bitAt b x = false := by
          intro x hx hmx
          rw [bitAt_add_pow2 hmu] at hmx
          by_cases hxu : x = u
          · subst hxu; exact hbu
          · have hne : (x == u) = false := beq_false_of_ne hxu
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hmx
            have hd' := hdisj x hx
            rw [hmx] at hd'; simpa using hd'
        have hb0 := hnotb a ha h0
        have hb1 := hnotb (a + d) (by omega) h1
        have hb2 := hnotb (a + 2 * d) (by omega) h2
        have hb3 := hnotb (a + 3 * d) hadlt h3
        rcases hcov_ad with (((hb | hb) | hb) | hb) | ⟨pq, hpq, hp1, hp2⟩
        · rw [hb0] at hb; cases hb
        · rw [hb1] at hb; cases hb
        · rw [hb2] at hb; cases hb
        · rw [hb3] at hb; cases hb
        · unfold pairsValid at hval
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne,
                     ne_eq, Bool.not_eq_true'] at hval
          have hpv := hval.2 pq hpq
          have hin_mu : ∀ x, x ∈ [a, a + d, a + 2 * d, a + 3 * d] → bitAt (m + 2 ^ u) x = true := by
            intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hm1 := hin_mu pq.1 hp1
          have hm2 := hin_mu pq.2 hp2
          rw [bitAt_add_pow2 hmu] at hm1 hm2
          have heq1 : pq.1 = u := by
            by_cases h1' : pq.1 = u; exact h1'
            simp [beq_false_of_ne h1', hpv.1.1.1.2] at hm1
          have heq2 : pq.2 = u := by
            by_cases h2' : pq.2 = u; exact h2'
            simp [beq_false_of_ne h2', hpv.1.2] at hm2
          exact hpv.1.1.1.1.2 (heq1.trans heq2.symm)
    -- Now choose Breaker's reply `v`: if `u` is in some pair `(p, q)`, play its partner; else play any free vertex!
    have hdisj_u : ∀ i < N, !(bitAt (m + 2 ^ u) i && bitAt b i) = true := by
      intro i hi; rw [bitAt_add_pow2 hmu]
      by_cases hiu : i = u
      · subst hiu; simp [hbu]
      · simp only [beq_false_of_ne hiu, Bool.false_eq_true, ↓reduceIte]; exact hdisj i hi
    have hreply : ∃ v, v < N ∧ bitAt (m + 2 ^ u) v = false ∧ bitAt b v = false ∧
        (∀ pq ∈ pairs, (pq.1 = u ∨ pq.2 = u) → (pq.1 = v ∨ pq.2 = v)) ∨
        (∀ i < N, bitAt (m + 2 ^ u) i = true ∨ bitAt b i = true) := by
      cases hf : pairs.find? (fun pq => pq.1 == u || pq.2 == u) with
      | some pq0 =>
        have hpq0_mem := List.mem_of_find?_eq_some hf
        have hpq0_hit := List.find?_some hf
        unfold pairsValid at hval
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne,
                   ne_eq, Bool.not_eq_true'] at hval
        have hv0 := hval.2 pq0 hpq0_mem
        simp only [Bool.or_eq_true, beq_iff_eq] at hpq0_hit
        have huniq : ∀ pq ∈ pairs, (pq.1 = u ∨ pq.2 = u) → pq = pq0 := by
          intro pq hpq hhit
          -- By Nodup of `pairVerts pairs`, `u` appears at most once in `pairVerts pairs`!
          have hnodup_pair : ∀ {L : List (Nat × Nat)} (x : Nat) (p1 p2 : Nat × Nat),
              (pairVerts L).Nodup → p1 ∈ L → p2 ∈ L →
              (p1.1 = x ∨ p1.2 = x) → (p2.1 = x ∨ p2.2 = x) → p1 = p2 := by
            intro L x p1 p2; induction L with
            | nil => intro _ h; cases h
            | cons a t ih =>
              intro hnd hp1 hp2 hx1 hx2
              simp only [pairVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
              have hnot_in_t : ∀ p ∈ t, p.1 ≠ x ∧ p.2 ≠ x → True := fun _ _ _ => trivial
              have ha_mem : ∀ p ∈ t, (p.1 = x ∨ p.2 = x) → x ∈ pairVerts t := fun p hp hx =>
                List.mem_flatMap.mpr ⟨p, hp, by rcases hx with h | h <;> simp [h]⟩
              rcases List.mem_cons.mp hp1 with rfl | ht1 <;> rcases List.mem_cons.mp hp2 with rfl | ht2
              · rfl
              · exfalso
                rcases hx1 with h | h
                · exact hnd.1 (List.mem_cons_of_mem p1.2 (h ▸ ha_mem p2 ht2 hx2))
                · exact hnd.2.1 (h ▸ ha_mem p2 ht2 hx2)
              · exfalso
                rcases hx2 with h | h
                · exact hnd.1 (List.mem_cons_of_mem p2.2 (h ▸ ha_mem p1 ht1 hx1))
                · exact hnd.2.1 (h ▸ ha_mem p1 ht1 hx1)
              · exact ih hnd.2.2 ht1 ht2 hx1 hx2
          exact hnodup_pair u pq pq0 hval.1 hpq hpq0_mem hhit hpq0_hit
        rcases hpq0_hit with h1 | h2
        · refine ⟨pq0.2, Or.inl ⟨hv0.1.1.1.1.1.2, ?_, hv0.2, fun pq hpq hhit => ?_⟩⟩
          · rw [bitAt_add_pow2 hmu]
            have hne : pq0.2 ≠ u := by rw [← h1]; exact Ne.symm hv0.1.1.1.1.2
            simp [beq_false_of_ne hne, hv0.1.2]
          · rw [huniq pq hpq hhit]; exact Or.inr rfl
        · refine ⟨pq0.1, Or.inl ⟨hv0.1.1.1.1.1.1, ?_, hv0.1.1.2, fun pq hpq hhit => ?_⟩⟩
          · rw [bitAt_add_pow2 hmu]
            have hne : pq0.1 ≠ u := by rw [← h2]; exact hv0.1.1.1.1.2
            simp [beq_false_of_ne hne, hv0.1.1.1.2]
          · rw [huniq pq hpq hhit]; exact Or.inl rfl
      | none =>
        have hnot_in : ∀ pq ∈ pairs, ¬ (pq.1 = u ∨ pq.2 = u) := by
          intro pq hpq hhit
          have hfn := List.find?_eq_none.mp hf pq hpq
          rcases hhit with h | h <;> simp [h] at hfn
        cases hfree : (List.range N).find? (fun i => !bitAt (m + 2 ^ u) i && !bitAt b i) with
        | some v =>
          have hvlt := List.mem_range.mp (List.mem_of_find?_eq_some hfree)
          have hvs := List.find?_some hfree
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvs
          exact ⟨v, Or.inl ⟨hvlt, hvs.1, hvs.2, fun pq hpq hhit => absurd hhit (hnot_in pq hpq)⟩⟩
        | none =>
          refine ⟨0, Or.inr (fun i hi => ?_)⟩
          have hfn := List.find?_eq_none.mp hfree i (List.mem_range.mpr hi)
          cases h1 : bitAt (m + 2 ^ u) i <;> cases h2 : bitAt b i
          · simp [h1, h2] at hfn
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
    rcases hreply with ⟨v, hbr | hfull⟩
    · rcases hbr with ⟨hv, hmv, hbv, hkeep⟩
      have huv : u ≠ v := by
        intro heq; subst heq; rw [bitAt_add_pow2 hmu] at hmv; simp at hmv
      refine BreakerWins4.breakerMove hno4_u ⟨hv, hmv, hbv⟩ ?_
      let pairs' := pairs.filter (fun pq => pq.1 != u && pq.2 != u && pq.1 != v && pq.2 != v)
      have hdrop1 := (disjoint_count_drop hu hmu hbu).1
      have hdrop2 := (disjoint_count_drop hv hmv hbv).2
      have hrem' : countN (fun j => !bitAt (m + 2 ^ u) j && !bitAt (b + 2 ^ v) j) N ≤ rem := by omega
      have hdisj' : ∀ i < N, !(bitAt (m + 2 ^ u) i && bitAt (b + 2 ^ v) i) = true := by
        intro i hi; rw [bitAt_add_pow2 hbv]
        by_cases hiv : i = v
        · subst hiv; simp [hmv]
        · simp only [beq_false_of_ne hiv, Bool.false_eq_true, ↓reduceIte]; exact hdisj_u i hi
      have hval' := pair_remove_valid hval u v hmu hbv
      have hcov' : pairsCover4 N (b + 2 ^ v) pairs' = true := by
        unfold pairsCover4 at hcov ⊢
        refine List.all_eq_true.mpr (fun a ha => List.all_eq_true.mpr (fun d hd => ?_))
        have hcur := List.all_eq_true.mp (List.all_eq_true.mp hcov a ha) d hd
        by_cases hc1 : 1 ≤ d
        · by_cases hc2 : a + 3 * d < N
          · have hct : (1 ≤ d && a + 3 * d < N) = true := by simp [hc1, hc2]
            simp only [hct, ↓reduceIte, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
                       List.contains_eq_mem, decide_eq_true_eq] at hcur ⊢
            have hlift : ∀ x, bitAt b x = true → bitAt (b + 2 ^ v) x = true := by
              intro x hx; rw [bitAt_add_pow2 hbv]; by_cases hxv : x = v
              · subst hxv; simp
              · simp [beq_false_of_ne hxv, hx]
            rcases hcur with (((h0 | h1) | h2) | h3) | ⟨pq, hpq, hp1, hp2⟩
            · exact Or.inl (Or.inl (Or.inl (Or.inl (hlift _ h0))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr (hlift _ h1))))
            · exact Or.inl (Or.inl (Or.inr (hlift _ h2)))
            · exact Or.inl (Or.inr (hlift _ h3))
            · by_cases hv_in : pq.1 = v ∨ pq.2 = v
              · have hv_ap : v ∈ [a, a + d, a + 2 * d, a + 3 * d] := by
                  rcases hv_in with rfl | rfl <;> assumption
                have hbv1 : bitAt (b + 2 ^ v) v = true := by rw [bitAt_add_pow2 hbv]; simp
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_ap
                rcases hv_ap with rfl | rfl | rfl | rfl
                · exact Or.inl (Or.inl (Or.inl (Or.inl hbv1)))
                · exact Or.inl (Or.inl (Or.inl (Or.inr hbv1)))
                · exact Or.inl (Or.inl (Or.inr hbv1))
                · exact Or.inl (Or.inr hbv1)
              · have hu_not : ¬ (pq.1 = u ∨ pq.2 = u) := fun h => hv_in (hkeep pq hpq h)
                right
                refine ⟨pq, List.mem_filter.mpr ⟨hpq, ?_⟩, hp1, hp2⟩
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
                exact ⟨⟨⟨fun h => hu_not (Or.inl h), fun h => hu_not (Or.inr h)⟩,
                        fun h => hv_in (Or.inl h)⟩, fun h => hv_in (Or.inr h)⟩
          · simp [hc2]
        · simp [hc1]
      exact ih (m + 2 ^ u) (b + 2 ^ v) pairs' hrem' hdisj' hno4_u hval' hcov'
    · exact BreakerWins4.full hno4_u hfull

/-- Pairing-leaf Breaker certificate tree for `BreakerWins4`. -/
inductive BreakerTree4 where
  | pair (pairs : List (Nat × Nat))
  | mv (i : Nat) (child : BreakerTree4)
  | all (children : List BreakerTree4)

def verifyFreeKids4 (N m b : Nat) (chk : Nat → Nat → Bool → BreakerTree4 → Bool) :
    List Nat → List BreakerTree4 → Bool
  | [], [] => true
  | i :: is, kids =>
      if !bitAt m i && !bitAt b i then
        match kids with
        | [] => false
        | k :: ks => chk (m + 2 ^ i) b false k && verifyFreeKids4 N m b chk is ks
      else verifyFreeKids4 N m b chk is kids
  | [], _ :: _ => false

def verifyBreakerTree4 (N : Nat) : Nat → Nat → Nat → Bool → BreakerTree4 → Bool
  | 0, _, _, _, _ => false
  | _, m, b, tm, .pair pairs =>
      tm && !has4APMask N m &&
      (List.range N).all (fun i => !(bitAt m i && bitAt b i)) &&
      pairsValid N m b pairs && pairsCover4 N b pairs
  | fuel + 1, m, b, tm, .mv i child =>
      !tm && !has4APMask N m && i < N && !bitAt m i && !bitAt b i &&
      verifyBreakerTree4 N fuel m (b + 2 ^ i) true child
  | fuel + 1, m, b, tm, .all kids =>
      tm && !has4APMask N m &&
      verifyFreeKids4 N m b (verifyBreakerTree4 N fuel) (List.range N) kids

theorem verifyFreeKids4_sound (N m b : Nat) (chk : Nat → Nat → Bool → BreakerTree4 → Bool)
    (hchk : ∀ i k, chk (m + 2 ^ i) b false k = true → BreakerWins4 N (m + 2 ^ i) b false) :
    ∀ (is : List Nat) (kids : List BreakerTree4),
      verifyFreeKids4 N m b chk is kids = true →
      ∀ i ∈ is, bitAt m i = false → bitAt b i = false → BreakerWins4 N (m + 2 ^ i) b false := by
  intro is
  induction is with
  | nil => intro _ _ _ h; cases h
  | cons x xs ih =>
    intro kids h i hi hmi hbi
    unfold verifyFreeKids4 at h
    by_cases hfx : (!bitAt m x && !bitAt b x) = true
    · simp only [hfx, ↓reduceIte] at h
      cases kids with
      | nil => cases h
      | cons k ks =>
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.mp hi with rfl | hxs
        · exact hchk i k h.1
        · exact ih ks h.2 i hxs hmi hbi
    · have hfxf : (!bitAt m x && !bitAt b x) = false := by
        cases h' : (!bitAt m x && !bitAt b x); rfl; exact absurd h' hfx
      simp only [hfxf, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp hi with rfl | hxs
      · simp [hmi, hbi] at hfxf
      · exact ih kids h i hxs hmi hbi

theorem verifyBreakerTree4_sound (N : Nat) :
    ∀ (fuel : Nat) (t : BreakerTree4) (m b : Nat) (tm : Bool),
      verifyBreakerTree4 N fuel m b tm t = true → BreakerWins4 N m b tm := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel ih =>
    intro t m b tm h
    cases t with
    | pair pairs =>
      unfold verifyBreakerTree4 at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at h
      rcases h with ⟨⟨⟨⟨rfl, hno4⟩, hdisj⟩, hval⟩, hcov⟩
      exact breakerWins4_of_pairing N N m b pairs (by
        have hle : ∀ k, countN (fun j => !bitAt m j && !bitAt b j) k ≤ k := by
          intro k; induction k with
          | zero => simp [countN]
          | succ n ihn => simp only [countN]; split <;> omega
        exact hle N) (fun i hi => by simp [hdisj i hi]) hno4 hval hcov
    | mv i child =>
      unfold verifyBreakerTree4 at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨htm, hno4⟩, hilt⟩, hmi⟩, hbi⟩, hrec⟩
      subst htm
      exact BreakerWins4.breakerMove hno4 ⟨hilt, hmi, hbi⟩ (ih child m (b + 2 ^ i) true hrec)
    | all kids =>
      unfold verifyBreakerTree4 at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨⟨rfl, hno4⟩, hkids⟩
      refine BreakerWins4.makerTurn hno4 (fun i hi hmi hbi => ?_)
      exact verifyFreeKids4_sound N m b (verifyBreakerTree4 N fuel)
        (fun j k hk => ih k (m + 2 ^ j) b false hk) (List.range N) kids hkids i (List.mem_range.mpr hi) hmi hbi

/-- Ascending-order Maker stream verifier for `MakerWins4`. -/
def checkAllFreeAsc (m b : Nat) (f : Nat → List Nat → Option (List Nat)) :
    List Nat → List Nat → Option (List Nat)
  | [], st => some st
  | i :: is, st =>
      if !bitAt m i && !bitAt b i then
        match f i st with
        | none => none
        | some st' => checkAllFreeAsc m b f is st'
      else checkAllFreeAsc m b f is st

def verifyMaker4 (N : Nat) : Nat → Nat → Nat → Bool → List Nat → Option (List Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, m, b, tm, st =>
      if has4APMask N m then some st
      else if tm then
        match st with
        | [] => none
        | mv :: rest =>
            if mv < N && !bitAt m mv && !bitAt b mv then
              verifyMaker4 N fuel (m + 2 ^ mv) b false rest
            else none
      else
        if (List.range N).any (fun i => !bitAt m i && !bitAt b i) then
          checkAllFreeAsc m b (fun i st' => verifyMaker4 N fuel m (b + 2 ^ i) true st') (List.range N) st
        else none

theorem checkAllFreeAsc_sound {m b : Nat} {f : Nat → List Nat → Option (List Nat)} {P : Nat → Prop}
    (hf : ∀ i st st', f i st = some st' → P i) :
    ∀ (is : List Nat) (st st' : List Nat), checkAllFreeAsc m b f is st = some st' →
      ∀ i ∈ is, bitAt m i = false → bitAt b i = false → P i := by
  intro is; induction is with
  | nil => intro _ _ _ _ hi; cases hi
  | cons x xs ih =>
    intro st st' h i hi hmi hbi
    unfold checkAllFreeAsc at h
    by_cases hfx : (!bitAt m x && !bitAt b x) = true
    · simp only [hfx, ↓reduceIte] at h
      cases hrec : f x st with
      | none => rw [hrec] at h; cases h
      | some st1 =>
        rw [hrec] at h
        rcases List.mem_cons.mp hi with rfl | hxs
        · exact hf i st st1 hrec
        · exact ih st1 st' h i hxs hmi hbi
    · have hfxf : (!bitAt m x && !bitAt b x) = false := by
        cases h' : (!bitAt m x && !bitAt b x); rfl; exact absurd h' hfx
      simp only [hfxf, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp hi with rfl | hxs
      · simp [hmi, hbi] at hfxf
      · exact ih st st' h i hxs hmi hbi

theorem verifyMaker4_sound (N : Nat) :
    ∀ fuel m b tm st st', verifyMaker4 N fuel m b tm st = some st' → MakerWins4 N m b tm := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro m b tm st st' h
    unfold verifyMaker4 at h
    by_cases hw : has4APMask N m = true
    · exact MakerWins4.won hw
    · have hwf : has4APMask N m = false := by cases h' : has4APMask N m; rfl; exact absurd h' hw
      simp only [hwf, Bool.false_eq_true, ↓reduceIte] at h
      cases tm with
      | true =>
        simp only [↓reduceIte] at h
        cases st with
        | nil => cases h
        | cons mv rest =>
          by_cases hc : (mv < N && !bitAt m mv && !bitAt b mv) = true
          · simp only [hc, ↓reduceIte] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
            exact MakerWins4.makerMove ⟨hc.1.1, hc.1.2, hc.2⟩ (ih _ _ _ _ _ h)
          · have hcf : (mv < N && !bitAt m mv && !bitAt b mv) = false := by
              cases h' : (mv < N && !bitAt m mv && !bitAt b mv); rfl; exact absurd h' hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hop : (List.range N).any (fun i => !bitAt m i && !bitAt b i) = true
        · simp only [hop, ↓reduceIte] at h
          have hex : ∃ i < N, bitAt m i = false ∧ bitAt b i = false := by
            simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hop
            rcases hop with ⟨i, hi, hm, hb⟩; exact ⟨i, hi, hm, hb⟩
          refine MakerWins4.breakerTurn hex (fun i hi hmi hbi => ?_)
          exact checkAllFreeAsc_sound (fun j _ _ hs => ih _ _ _ _ _ hs) (List.range N) st st' h
            i (List.mem_range.mpr hi) hmi hbi
        · have hopf : (List.range N).any (fun i => !bitAt m i && !bitAt b i) = false := by
            cases h' : (List.range N).any (fun i => !bitAt m i && !bitAt b i); rfl; exact absurd h' hop
          simp only [hopf, Bool.false_eq_true, ↓reduceIte] at h; cases h

def mb4Tree12 : BreakerTree4 :=
  .all [
    .mv 2 (.pair [(3, 6), (5, 7), (8, 9), (4, 10)]),
    .mv 2 (.pair [(5, 7), (4, 10), (3, 6), (8, 9)]),
    .mv 4 (.pair [(1, 3), (0, 6), (5, 8), (7, 9), (10, 11)]),
    .mv 4 (.pair [(0, 1), (6, 9), (5, 7), (8, 10), (2, 11)]),
    .mv 3 (.all [
      .mv 6 (.pair [(1, 7), (5, 9), (8, 10), (2, 11)]),
      .mv 5 (.pair [(7, 10), (6, 8), (0, 2), (9, 11)]),
      .mv 6 (.pair [(1, 7), (5, 11), (8, 9)]),
      .mv 6 (.pair [(1, 10), (8, 11), (7, 9)]),
      .mv 8 (.pair [(0, 2), (5, 7), (1, 10)]),
      .mv 6 (.pair [(1, 10), (8, 9), (5, 11)]),
      .mv 6 (.pair [(1, 7), (9, 10), (5, 11)]),
      .mv 6 (.pair [(1, 7), (5, 11), (8, 10)]),
      .mv 6 (.pair [(1, 7), (8, 9), (5, 11)]),
      .mv 5 (.pair [(0, 2), (6, 8), (9, 10), (1, 7)])
    ]),
    .mv 7 (.pair [(2, 3), (8, 11), (4, 6), (0, 9)]),
    .mv 4 (.pair [(0, 3), (5, 7), (8, 9), (2, 11)]),
    .mv 3 (.all [
      .mv 4 (.pair [(6, 8), (9, 10), (5, 11)]),
      .mv 4 (.pair [(6, 8), (9, 10), (5, 11)]),
      .mv 4 (.pair [(5, 11), (6, 8), (9, 10)]),
      .mv 6 (.pair [(1, 10), (8, 9), (5, 11)]),
      .mv 8 (.pair [(4, 6), (1, 10), (9, 11)]),
      .mv 8 (.pair [(4, 5), (0, 2), (1, 10), (9, 11)]),
      .mv 6 (.pair [(9, 10), (1, 4), (5, 11)]),
      .mv 6 (.pair [(5, 11), (8, 10), (1, 4)]),
      .mv 6 (.pair [(1, 4), (8, 9), (5, 11)]),
      .mv 5 (.pair [(1, 4), (0, 2), (6, 8), (9, 10)])
    ]),
    .mv 7 (.pair [(4, 6), (0, 9), (10, 11), (2, 5), (1, 3)]),
    .mv 7 (.pair [(3, 6), (0, 1), (2, 4), (8, 10), (5, 11)]),
    .mv 4 (.pair [(8, 9), (0, 3), (5, 7), (2, 11)]),
    .mv 2 (.pair [(5, 7), (1, 10), (8, 9), (4, 6), (0, 3)])
  ]

private def mb4s_0 : List Nat := [6, 4, 5, 3, 7, 3, 3, 3, 3, 3, 3, 5, 3, 7, 3, 3, 3, 3, 3, 3, 8, 2, 10, 2, 2, 2, 2, 2, 2, 8, 2, 10, 2, 2, 2, 2, 2, 2, 8, 2, 10, 2, 2, 2, 2, 2, 2, 5, 3, 3, 7, 3, 3, 3, 3, 3, 5, 3, 3, 7, 3, 3, 3, 3, 3, 5, 3, 3, 7, 3, 3, 3, 3, 3, 5, 3, 3, 7, 3, 3]
private def mb4s_1 : List Nat := [3, 3, 3, 5, 3, 3, 7, 3, 3, 3, 3, 3, 4, 5, 3, 7, 3, 3, 3, 3, 3, 3, 5, 3, 7, 3, 3, 3, 3, 3, 3, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 5, 3, 3, 7, 3, 3, 3, 3, 3, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0]
private def mb4s_2 : List Nat := [0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 8, 7, 5, 5, 5, 9, 5, 5, 5, 5, 7, 5, 5, 5, 9, 5, 5, 5, 5, 7, 5, 5, 5, 9, 5, 5, 5, 5, 7, 5, 5, 5, 9, 5, 5, 5, 5, 10, 4, 4, 4, 12, 4, 4, 4, 4, 10, 4, 4, 4, 12, 4, 4, 4, 4, 10, 4]
private def mb4s_3 : List Nat := [4, 4, 12, 4, 4, 4, 4, 7, 5, 5, 5, 5, 9, 5, 5, 5, 7, 5, 5, 5, 5, 9, 5, 5, 5, 7, 5, 5, 5, 5, 9, 5, 5, 5, 8, 4, 2, 10, 2, 2, 2, 2, 2, 2, 4, 2, 10, 2, 2, 2, 2, 2, 2, 7, 5, 5, 5, 9, 5, 5, 5, 5, 7, 5, 5, 5, 9, 5, 5, 5, 5, 4, 2, 2, 10, 2, 2, 2, 2, 2]
private def mb4s_4 : List Nat := [4, 2, 2, 10, 2, 2, 2, 2, 2, 4, 2, 2, 10, 2, 2, 2, 2, 2, 7, 5, 5, 5, 5, 9, 5, 5, 5, 4, 2, 2, 10, 2, 2, 2, 2, 2, 4, 2, 2, 10, 2, 2, 2, 2, 2, 9, 3, 12, 12, 12, 12, 12, 12, 12, 7, 5, 5, 8, 5, 5, 5, 3, 12, 0, 0, 0, 0, 0, 0, 0, 3, 12, 0, 0, 0, 0, 0, 0, 0, 8]
private def mb4s_5 : List Nat := [7, 7, 7, 7, 10, 11, 11, 11, 11, 12, 11, 7, 7, 7, 3, 12, 0, 0, 0, 0, 0, 0, 0, 3, 12, 0, 0, 0, 0, 0, 0, 0, 3, 12, 0, 0, 0, 0, 0, 0, 0, 3, 12, 0, 0, 0, 0, 0, 0, 0, 3, 12, 0, 0, 0, 0, 0, 0, 0, 3, 7, 5, 5, 8, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 8, 4, 2, 10, 2, 2]
private def mb4s_6 : List Nat := [2, 2, 2, 2, 4, 2, 10, 2, 2, 2, 2, 2, 2, 10, 4, 4, 4, 12, 4, 4, 4, 4, 4, 2, 2, 10, 2, 2, 2, 2, 2, 9, 7, 7, 7, 7, 3, 12, 0, 0, 0, 0, 0, 7, 7, 7, 4, 2, 2, 10, 2, 2, 2, 2, 2, 4, 2, 2, 10, 2, 2, 2, 2, 2, 9, 7, 7, 7, 7, 7, 3, 12, 0, 0, 0, 0, 0, 7, 7, 4]
private def mb4s_7 : List Nat := [2, 2, 10, 2, 2, 2, 2, 2, 4, 2, 2, 10, 2, 2, 2, 2, 2, 4, 8, 2, 10, 2, 2, 2, 2, 2, 2, 2, 8, 0, 0, 0, 0, 0, 0, 0, 3, 5, 5, 9, 12, 0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 5, 9, 5, 5, 5, 5, 2, 2]
private def mb4s_8 : List Nat := [2, 2, 2, 2, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 3, 5, 4, 4, 7, 9, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 9, 12, 0, 0, 0, 0, 0, 0, 0, 9, 12, 0, 0, 0, 0, 0, 0, 0, 9, 12, 0, 0, 0, 0]
private def mb4s_9 : List Nat := [0, 0, 0, 9, 12, 0, 0, 0, 0, 0, 0, 0, 9, 12, 0, 0, 0, 0, 0, 0, 0, 4, 5, 5, 5, 2, 1, 0, 0, 0, 0, 0, 5, 5, 5, 5, 9, 12, 0, 0, 0, 0, 0, 0, 0, 9, 12, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 2, 4, 1, 1, 1, 1, 1, 9, 9, 4, 5, 3, 3, 7, 3, 3, 3, 3, 3, 2]
private def mb4s_10 : List Nat := [8, 0, 0, 0, 0, 0, 0, 0, 5, 3, 3, 7, 3, 3, 3, 3, 3, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 5, 3, 3, 3, 7, 3, 3, 3, 3, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0]
private def mb4s_11 : List Nat := [4, 5, 3, 3, 7, 3, 3, 3, 3, 3, 2, 8, 0, 0, 0, 0, 0, 0, 0, 5, 3, 3, 7, 3, 3, 3, 3, 3, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 5, 3, 3, 3, 7, 3, 3, 3, 3, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0]
private def mb4s_12 : List Nat := [0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 4, 5, 3, 3, 7, 3, 3, 3, 3, 3, 2, 8, 0, 0, 0, 0, 0, 0, 0, 5, 3, 3, 7, 3, 3, 3, 3, 3, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 5, 3, 3, 3, 7, 3, 3, 3, 3, 2, 8, 0, 0, 0]
private def mb4s_13 : List Nat := [0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 4, 5, 3, 3, 7, 3, 3, 3, 3, 3, 2, 8, 0, 0, 0, 0, 0, 0, 0, 5, 3, 3, 7, 3, 3, 3, 3, 3, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 5, 3, 3]
private def mb4s_14 : List Nat := [3, 7, 3, 3, 3, 3, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0]

def mb4Stream13 : List Nat := List.flatten [
  mb4s_0, mb4s_1, mb4s_2, mb4s_3, mb4s_4, mb4s_5, mb4s_6, mb4s_7,
  mb4s_8, mb4s_9, mb4s_10, mb4s_11, mb4s_12, mb4s_13, mb4s_14
]

/-- **CROWN THEOREM 2 (`F11` / `M25`): EXACT 4-AP MAKER–BREAKER THRESHOLD `M_MF(4) = 13`!** -/
theorem exact_maker_breaker_4ap_mf_eq_13 :
    BreakerWins4 12 0 0 true ∧ MakerWins4 13 0 0 true :=
  ⟨verifyBreakerTree4_sound 12 10 mb4Tree12 0 0 true (by decide +kernel),
   verifyMaker4_sound 13 15 0 0 true mb4Stream13 [] (by decide +kernel)⟩

/-! ### Part 3 (`F07` / `S3`): 5 Consecutive Paley–Sárközy Exact Closures Crossing `p = 500` (`449..521`) -/

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsQR (p r : Nat) : Prop :=
  r % p ≠ 0 ∧ ∃ x : Nat, x < p ∧ (x * x) % p = r % p

def IsQNR (p r : Nat) : Prop :=
  r % p ≠ 0 ∧ ¬ ∃ x : Nat, x < p ∧ (x * x) % p = r % p

def IsModSet (p : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ ∀ a ∈ A, a < p

def IsSqDiffFree (p : Nat) (A : List Nat) : Prop :=
  IsModSet p A ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ IsQR p ((a + p - b) % p)

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
      · exact h1
      · exfalso; exact ha (hp' ▸ Nat.gcd_dvd_right p a)
    exact hcop.dvd_of_dvd_mul_left h

theorem prime_mul_mod_eq_zero {p a b : Nat} (hp : IsPrimeNat p)
    (h : (a * b) % p = 0) : a % p = 0 ∨ b % p = 0 := by
  rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h) with h1 | h2
  · exact Or.inl (Nat.mod_eq_zero_of_dvd h1)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd h2)

theorem mod_add_cancel_right {p x y z : Nat} (hp : 0 < p) (hx : x < p) (hy : y < p)
    (h : (x + z) % p = (y + z) % p) : x = y := by
  have h1 : (x + z % p) % p = (y + z % p) % p := by
    calc (x + z % p) % p = (x % p + (z % p) % p) % p := Nat.add_mod x (z % p) p
      _ = (x % p + z % p) % p := by rw [Nat.mod_mod]
      _ = (x + z) % p := (Nat.add_mod x z p).symm
      _ = (y + z) % p := h
      _ = (y % p + z % p) % p := Nat.add_mod y z p
      _ = (y % p + (z % p) % p) % p := by rw [Nat.mod_mod]
      _ = (y + z % p) % p := (Nat.add_mod y (z % p) p).symm
  have hz : z % p < p := Nat.mod_lt z hp
  by_cases c1 : x + z % p < p <;> by_cases c2 : y + z % p < p
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
  · have h2 : (y + z % p) % p = y + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt c1, h2] at h1; omega
  · have h2 : (x + z % p) % p = x + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2, Nat.mod_eq_of_lt c2] at h1; omega
  · have h2a : (x + z % p) % p = x + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2b : (y + z % p) % p = y + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2a, h2b] at h1; omega

theorem prime_mul_cancel_left {p a b c : Nat} (hp : IsPrimeNat p)
    (ha : a % p ≠ 0) (hb : b < p) (hc : c < p) (h : (a * b) % p = (a * c) % p) : b = c := by
  have haux : ∀ x y : Nat, x < p → y < p → y ≤ x → (a * x) % p = (a * y) % p → x = y := by
    intro x y hx hy hle heq
    have hsub : (a * (x - y)) % p = 0 := by
      have hmul : a * (x - y) + a * y = a * x := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have h1 : (a * (x - y) + a * y) % p = (a * y) % p := by rw [hmul, heq]
      have h2 : (((a * (x - y)) % p) + a * y) % p = (0 + a * y) % p := by
        rw [Nat.add_mod ((a * (x - y)) % p), Nat.mod_mod, ← Nat.add_mod, h1, Nat.zero_add]
      exact mod_add_cancel_right (by have := hp.1; omega)
        (Nat.mod_lt _ (by have := hp.1; omega)) (by have := hp.1; omega) h2
    rcases prime_mul_mod_eq_zero hp hsub with h0 | hxy
    · exact False.elim (ha h0)
    · rw [Nat.mod_eq_of_lt (by omega)] at hxy; omega
  rcases Nat.le_total b c with hbc | hcb
  · exact (haux c b hc hb hbc h.symm).symm
  · exact haux b c hb hc hcb h

theorem prime_exists_inv {p a : Nat} (hp : IsPrimeNat p) (ha : a % p ≠ 0) :
    ∃ b : Nat, b < p ∧ (a * b) % p = 1 := by
  let L := List.range p
  let M := L.map (fun b => (a * b) % p)
  have hMnd : M.Nodup := by
    refine nodup_map_of_injOn List.nodup_range ?_
    intro x hx y hy hxy
    exact prime_mul_cancel_left hp ha (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
  by_cases h1 : 1 ∈ M
  · rcases List.mem_map.mp h1 with ⟨b, hb, hfb⟩
    exact ⟨b, List.mem_range.mp hb, hfb⟩
  · exfalso
    have hsub : ∀ x ∈ M, x ∈ (List.range p).erase 1 := by
      intro x hx
      have hne : x ≠ 1 := fun h => h1 (h ▸ hx)
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (Nat.mod_lt _ (by have := hp.1; omega)))
    have hle := nodup_length_le_of_subset hMnd hsub
    have h1mem : 1 ∈ List.range p := List.mem_range.mpr (by have := hp.1; omega)
    rw [List.length_map, List.length_range, List.length_erase_of_mem h1mem, List.length_range] at hle
    have := hp.1; omega

theorem sq_mod_eq_iff {p x y : Nat} (hp : IsPrimeNat p) (hx : x < p) (hy : y < p)
    (h : (x * x) % p = (y * y) % p) : x = y ∨ x + y = p := by
  have haux : ∀ a b : Nat, a < p → b < p → b ≤ a → (a * a) % p = (b * b) % p → a = b ∨ a + b = p := by
    intro a b ha hb hba heq
    have hdiff : ((a - b) * (a + b)) % p = 0 := by
      have hid : (a - b) * (a + b) + b * b = a * a := by
        have h1 : (a - b) * a + b * a = a * a := by rw [← Nat.add_mul, Nat.sub_add_cancel hba]
        have h2 : (a - b) * b + b * b = a * b := by rw [← Nat.add_mul, Nat.sub_add_cancel hba]
        have hcomm : a * b = b * a := Nat.mul_comm a b
        rw [Nat.mul_add]; omega
      have hmod : ((a - b) * (a + b) + b * b) % p = (b * b) % p := by rw [hid, heq]
      have h2 : (((a - b) * (a + b)) % p + b * b) % p = (0 + b * b) % p := by
        rw [Nat.add_mod ((a - b) * (a + b) % p), Nat.mod_mod, ← Nat.add_mod, hmod, Nat.zero_add]
      exact mod_add_cancel_right (by have := hp.1; omega) (Nat.mod_lt _ (by have := hp.1; omega))
        (by have := hp.1; omega) h2
    rcases prime_mul_mod_eq_zero hp hdiff with h1 | h2
    · left; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    · by_cases hab0 : a + b = 0
      · left; omega
      · right
        by_cases hlt : a + b < p
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · have hsub := Nat.mod_eq_sub_mod (show p ≤ a + b by omega)
          rw [hsub, Nat.mod_eq_of_lt (by omega)] at h2; omega
  rcases Nat.le_total x y with hxy | hyx
  · rcases haux y x hy hx hxy h.symm with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr (by omega)
  · exact haux x y hx hy hyx h

def qrList (p : Nat) : List Nat :=
  (List.range ((p - 1) / 2)).map (fun k => ((k + 1) * (k + 1)) % p)

theorem qrList_nodup {p : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1) : (qrList p).Nodup := by
  unfold qrList
  refine nodup_map_of_injOn List.nodup_range ?_
  intro k1 hk1 k2 hk2 heq
  have h1 := List.mem_range.mp hk1
  have h2 := List.mem_range.mp hk2
  rcases sq_mod_eq_iff hp (by omega) (by omega) heq with h | h <;> omega

theorem mem_qrList_iff {p r : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1) (hr : r < p) :
    r ∈ qrList p ↔ IsQR p r := by
  constructor
  · intro hmem
    unfold qrList at hmem
    rcases List.mem_map.mp hmem with ⟨k, hk, rfl⟩
    have hlt := List.mem_range.mp hk
    refine ⟨?_, k + 1, by omega, by rw [Nat.mod_mod]⟩
    intro h0; rw [Nat.mod_mod] at h0
    rcases prime_mul_mod_eq_zero hp h0 with h | h <;> (rw [Nat.mod_eq_of_lt (by omega)] at h; omega)
  · rintro ⟨hr0, x, hxp, hxsq⟩
    rw [Nat.mod_eq_of_lt hr] at hr0 hxsq
    have hx0 : x ≠ 0 := by intro h; subst h; simp at hxsq; omega
    unfold qrList
    by_cases hhalf : x ≤ (p - 1) / 2
    · exact List.mem_map.mpr ⟨x - 1, List.mem_range.mpr (by omega), by
        rw [show x - 1 + 1 = x by omega, hxsq]⟩
    · have hmir : (p - x) * (p - x) % p = (x * x) % p := by
        have hsum : (p - x) * (p - x) + 2 * x * p = p * p + x * x := by
          have h1 : (p - x) * p + x * p = p * p := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h2 : (p - x) * x + x * x = p * x := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h3 : (p - x) * (p - x) + (p - x) * x = (p - x) * p := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have hcomm : p * x = x * p := Nat.mul_comm p x
          have h2x : 2 * x * p = x * p + x * p := by rw [Nat.two_mul, Nat.add_mul]
          omega
        have hL : ((p - x) * (p - x) + 2 * x * p) % p = ((p - x) * (p - x)) % p := Nat.add_mul_mod_self_right ..
        have hR : (p * p + x * x) % p = (x * x) % p := by rw [Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [← hL, hsum, hR]
      exact List.mem_map.mpr ⟨p - x - 1, List.mem_range.mpr (by omega), by
        rw [show p - x - 1 + 1 = p - x by omega, hmir, hxsq]⟩

theorem qnr_mul_qr_is_qnr {p g r : Nat} (hp : IsPrimeNat p)
    (hg : IsQNR p g) (hr : IsQR p r) : IsQNR p ((g * r) % p) := by
  rcases hr with ⟨hr0, x, _, hxsq⟩
  have hx0 : x % p ≠ 0 := by
    intro h0; have hmul : (x * x) % p = 0 := by rw [Nat.mul_mod, h0]; simp
    omega
  have hgr0 : ((g * r) % p) % p ≠ 0 := by
    rw [Nat.mod_mod]; intro h0
    rcases prime_mul_mod_eq_zero hp h0 with h | h
    · exact hg.1 h
    · exact hr0 h
  refine ⟨hgr0, ?_⟩
  rintro ⟨y, _, hysq⟩
  rw [Nat.mod_mod] at hysq
  obtain ⟨xi, _, hinv⟩ := prime_exists_inv hp hx0
  apply hg.2
  refine ⟨(y * xi) % p, Nat.mod_lt _ (by have := hp.1; omega), ?_⟩
  have h1 : (((y * xi) % p) * ((y * xi) % p)) % p = ((y * y) % p * ((xi * xi) % p)) % p := by
    have hL : (((y * xi) % p) * ((y * xi) % p)) % p = (y * xi * (y * xi)) % p := by
      rw [Nat.mul_mod ((y * xi) % p), Nat.mod_mod, ← Nat.mul_mod]
    have hR : ((y * y) % p * ((xi * xi) % p)) % p = (y * y * (xi * xi)) % p := by rw [← Nat.mul_mod]
    have hassoc : y * xi * (y * xi) = y * y * (xi * xi) := by grind
    rw [hL, hR, hassoc]
  rw [h1, hysq]
  have h2 : ((g * r) % p * ((xi * xi) % p)) % p = (g % p * (((x * xi) % p) * ((x * xi) % p) % p)) % p := by
    have hA : ((g * r) % p * ((xi * xi) % p)) % p = (g * (x * x) * (xi * xi)) % p := by
      calc ((g * r) % p * ((xi * xi) % p)) % p
          = (g % p * (r % p) % p * ((xi * xi) % p)) % p := by rw [← Nat.mul_mod g r]
        _ = (g % p * ((x * x) % p) % p * ((xi * xi) % p)) % p := by rw [hxsq]
        _ = ((g * (x * x)) % p * ((xi * xi) % p)) % p := by rw [← Nat.mul_mod g (x * x)]
        _ = (g * (x * x) * (xi * xi)) % p := by rw [← Nat.mul_mod]
    have hassoc : g * (x * x) * (xi * xi) = g * ((x * xi) * (x * xi)) := by grind
    have hB : (g * ((x * xi) * (x * xi))) % p = (g % p * (((x * xi) % p) * ((x * xi) % p) % p)) % p := by
      rw [Nat.mul_mod g ((x * xi) * (x * xi)), Nat.mul_mod (x * xi) (x * xi)]
    rw [hA, hassoc, hB]
  rw [h2, hinv]
  have hp1 : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)
  simp [hp1]

theorem qnr_mul_qnr_is_qr {p g r : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (hg : IsQNR p g) (hr : IsQNR p r) : IsQR p ((g * r) % p) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hrlt : r % p < p := Nat.mod_lt r hp_pos
  let Q := qrList p
  let gQ := Q.map (fun x => (g * x) % p)
  have hQnd : Q.Nodup := qrList_nodup hp hodd
  have hQlt : ∀ x ∈ Q, x < p := by
    intro x hx; unfold Q qrList at hx
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hp_pos
  have hgQnd : gQ.Nodup := by
    refine nodup_map_of_injOn hQnd ?_
    intro x hx y hy hxy
    exact prime_mul_cancel_left hp hg.1 (hQlt x hx) (hQlt y hy) hxy
  have hdisj : ∀ x ∈ Q, x ∉ gQ := by
    intro x hx hxg
    rcases List.mem_map.mp hxg with ⟨q, hq, hxq⟩
    have hqr_q : IsQR p q := (mem_qrList_iff hp hodd (hQlt q hq)).mp hq
    have hqnr_x : IsQNR p x := hxq ▸ qnr_mul_qr_is_qnr hp hg hqr_q
    have hqr_x : IsQR p x := (mem_qrList_iff hp hodd (hQlt x hx)).mp hx
    exact hqnr_x.2 hqr_x.2
  have hnd_all : (Q ++ gQ).Nodup := by
    rw [List.nodup_append]; exact ⟨hQnd, hgQnd, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hlen_all : (Q ++ gQ).length = p - 1 := by
    rw [List.length_append, List.length_map]; unfold Q qrList
    rw [List.length_map, List.length_range]; omega
  have hr_mem : r % p ∈ Q ++ gQ := by
    by_cases hm : r % p ∈ Q ++ gQ
    · exact hm
    · exfalso
      let nz := (List.range (p - 1)).map (fun k => k + 1)
      have hsub : ∀ x ∈ Q ++ gQ, x ∈ nz.erase (r % p) := by
        intro x hx
        have hne : x ≠ r % p := fun h => hm (h ▸ hx)
        have hxpos : 1 ≤ x ∧ x < p := by
          rcases List.mem_append.mp hx with hxQ | hxgQ
          · have hqr := (mem_qrList_iff hp hodd (hQlt x hxQ)).mp hxQ
            have hlt := hQlt x hxQ; have h0 := hqr.1; rw [Nat.mod_eq_of_lt hlt] at h0; omega
          · rcases List.mem_map.mp hxgQ with ⟨q, hq, rfl⟩
            have hqr := (mem_qrList_iff hp hodd (hQlt q hq)).mp hq
            have hqnr := qnr_mul_qr_is_qnr hp hg hqr
            have hlt := Nat.mod_lt (g * q) hp_pos; have h0 := hqnr.1; rw [Nat.mod_eq_of_lt hlt] at h0; omega
        exact (List.mem_erase_of_ne hne).mpr (List.mem_map.mpr ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩)
      have hle := nodup_length_le_of_subset hnd_all hsub
      have hrmem_nz : r % p ∈ nz := by
        have h0 := hr.1
        exact List.mem_map.mpr ⟨r % p - 1, List.mem_range.mpr (by omega), by omega⟩
      rw [hlen_all, List.length_erase_of_mem hrmem_nz, List.length_map, List.length_range] at hle
      have := hp.1; omega
  rcases List.mem_append.mp hr_mem with hrQ | hrgQ
  · exfalso
    have hqr := (mem_qrList_iff hp hodd hrlt).mp hrQ
    have : ∃ x < p, (x * x) % p = r % p := by
      rcases hqr.2 with ⟨x, hxp, hx⟩; rw [Nat.mod_mod] at hx; exact ⟨x, hxp, hx⟩
    exact hr.2 this
  · rcases List.mem_map.mp hrgQ with ⟨q, hq, hqg⟩
    have hqr_q : IsQR p q := (mem_qrList_iff hp hodd (hQlt q hq)).mp hq
    rcases hqr_q with ⟨_, x, _, hxsq⟩
    have hgr0 : ((g * r) % p) % p ≠ 0 := by
      rw [Nat.mod_mod]; intro h0
      rcases prime_mul_mod_eq_zero hp h0 with h | h
      · exact hg.1 h
      · exact hr.1 h
    refine ⟨hgr0, (g * x) % p, Nat.mod_lt _ hp_pos, ?_⟩
    rw [Nat.mod_mod]
    have h1 : (((g * x) % p) * ((g * x) % p)) % p = (g * ((g * q) % p)) % p := by
      have hL : (((g * x) % p) * ((g * x) % p)) % p = (g * x * (g * x)) % p := by
        rw [Nat.mul_mod ((g * x) % p), Nat.mod_mod, ← Nat.mul_mod]
      have hassoc : g * x * (g * x) = g * (g * (x * x)) := by grind
      calc (((g * x) % p) * ((g * x) % p)) % p
          = (g * (g * (x * x))) % p := by rw [hL, hassoc]
        _ = (g % p * ((g * (x * x)) % p)) % p := Nat.mul_mod g (g * (x * x)) p
        _ = (g % p * ((g % p * ((x * x) % p)) % p)) % p := by rw [Nat.mul_mod g (x * x) p]
        _ = (g % p * ((g % p * (q % p)) % p)) % p := by rw [hxsq]
        _ = (g % p * ((g * q) % p)) % p := by rw [← Nat.mul_mod g q p]
        _ = (g % p * (((g * q) % p) % p)) % p := by rw [Nat.mod_mod]
        _ = (g * ((g * q) % p)) % p := (Nat.mul_mod g ((g * q) % p) p).symm
    rw [h1, hqg, Nat.mul_mod g (r % p), Nat.mod_mod, ← Nat.mul_mod]

theorem qr_mul_qr_is_qr {p a b : Nat} (hp : IsPrimeNat p)
    (ha : IsQR p a) (hb : IsQR p b) : IsQR p ((a * b) % p) := by
  rcases ha with ⟨ha0, x, _, hx⟩
  rcases hb with ⟨hb0, y, _, hy⟩
  have hp_pos : 0 < p := by have := hp.1; omega
  have hab0 : ((a * b) % p) % p ≠ 0 := by
    rw [Nat.mod_mod]; intro h0
    rcases prime_mul_mod_eq_zero hp h0 with h | h
    · exact ha0 h
    · exact hb0 h
  refine ⟨hab0, (x * y) % p, Nat.mod_lt _ hp_pos, ?_⟩
  rw [Nat.mod_mod]
  have h1 : (((x * y) % p) * ((x * y) % p)) % p = ((x * x) % p * ((y * y) % p)) % p := by
    have hL : (((x * y) % p) * ((x * y) % p)) % p = (x * y * (x * y)) % p := by
      rw [Nat.mul_mod ((x * y) % p), Nat.mod_mod, ← Nat.mul_mod]
    have hR : ((x * x) % p * ((y * y) % p)) % p = (x * x * (y * y)) % p := by rw [← Nat.mul_mod]
    have hassoc : x * y * (x * y) = x * x * (y * y) := by grind
    rw [hL, hR, hassoc]
  rw [h1, hx, hy, ← Nat.mul_mod]

theorem inv_qnr_is_qnr {p d di : Nat} (hp : IsPrimeNat p)
    (hd : IsQNR p d) (hinv : (d * di) % p = 1) : IsQNR p di := by
  have hdi0 : di % p ≠ 0 := by
    intro h0; have : (d * di) % p = 0 := by rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
    omega
  refine ⟨hdi0, fun hqr => ?_⟩
  have hprod := qnr_mul_qr_is_qnr hp hd ⟨hdi0, hqr⟩
  rw [hinv] at hprod
  apply hprod.2
  refine ⟨1, by have := hp.1; omega, by simp⟩

def isPrimeBool (p : Nat) : Bool :=
  (2 ≤ p) && (List.range p).all (fun d => if d ≤ 1 then true else p % d != 0)

theorem isPrimeNat_of_bool {p : Nat} (h : isPrimeBool p = true) : IsPrimeNat p := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun d hd => ?_⟩
  rcases hd with ⟨q, hq⟩
  have hd_le : d ≤ p := by
    cases q with
    | zero => simp at hq; omega
    | succ q' => have : d * (q' + 1) = d * q' + d := Nat.mul_succ d q'; omega
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases h0 : d = 0
    · subst h0; simp at hq; omega
    · by_cases hpe : d = p
      · exact Or.inr hpe
      · exfalso
        have hall := h.2 d (by omega)
        have hnotle : ¬ (d ≤ 1) := by omega
        simp only [hnotle, ↓reduceIte, bne_iff_ne, ne_eq] at hall
        exact hall (by rw [hq, Nat.mul_mod_right])

def isQRBool (p r : Nat) : Bool :=
  (r % p != 0) && (List.range ((p - 1) / 2 + 1)).any (fun x => (x * x) % p == r % p)

theorem isQRBool_eq_true_iff {p r : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1) :
    isQRBool p r = true ↔ IsQR p r := by
  unfold isQRBool IsQR
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨h0, x, hx, hsq⟩
    exact ⟨h0, x, by have := hp.1; omega, hsq⟩
  · rintro ⟨h0, x, hxp, hsq⟩
    refine ⟨h0, ?_⟩
    by_cases hhalf : x ≤ (p - 1) / 2
    · exact ⟨x, by omega, hsq⟩
    · refine ⟨p - x, by omega, ?_⟩
      have hmir : (p - x) * (p - x) % p = (x * x) % p := by
        have hsum : (p - x) * (p - x) + 2 * x * p = p * p + x * x := by
          have h1 : (p - x) * p + x * p = p * p := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h2 : (p - x) * x + x * x = p * x := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h3 : (p - x) * (p - x) + (p - x) * x = (p - x) * p := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have hcomm : p * x = x * p := Nat.mul_comm p x
          have h2x : 2 * x * p = x * p + x * p := by rw [Nat.two_mul, Nat.add_mul]
          omega
        have hL : ((p - x) * (p - x) + 2 * x * p) % p = ((p - x) * (p - x)) % p := Nat.add_mul_mod_self_right ..
        have hR : (p * p + x * x) % p = (x * x) % p := by rw [Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [← hL, hsum, hR]
      rw [hmir, hsq]

/-- Depth-10 balanced `BoolTree` QR table (`2^10 = 1024`, supporting all primes `p ≤ 1024`). -/
inductive BoolTree where
  | leaf (b : Bool)
  | node (l r : BoolTree)

def BoolTree.ofFn (f : Nat → Bool) : Nat → Nat → BoolTree
  | 0, base => .leaf (f base)
  | d + 1, base => .node (BoolTree.ofFn f d base) (BoolTree.ofFn f d (base + 2 ^ d))

def BoolTree.get : BoolTree → Nat → Nat → Bool
  | .leaf b, _, _ => b
  | .node l r, d + 1, idx =>
      if idx < 2 ^ d then l.get d idx else r.get d (idx - 2 ^ d)
  | .node _ _, 0, _ => false

theorem BoolTree.get_ofFn (f : Nat → Bool) :
    ∀ (d base idx : Nat), idx < 2 ^ d →
      (BoolTree.ofFn f d base).get d idx = f (base + idx) := by
  intro d; induction d with
  | zero =>
    intro base idx hlt
    have : idx = 0 := by simp at hlt; omega
    subst this; simp [BoolTree.ofFn, BoolTree.get]
  | succ d ih =>
    intro base idx hlt
    simp only [BoolTree.ofFn, BoolTree.get]
    by_cases h : idx < 2 ^ d
    · simp only [h, ↓reduceIte]; exact ih base idx h
    · simp only [h, ↓reduceIte]
      have hsub : idx - 2 ^ d < 2 ^ d := by
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        omega
      rw [ih (base + 2 ^ d) (idx - 2 ^ d) hsub]; congr 1; omega

def BoolTree.getHalf : BoolTree → Nat → Nat → Bool
  | .leaf b, _, _ => b
  | .node l r, half, idx =>
      if idx < half then l.getHalf (half / 2) idx else r.getHalf (half / 2) (idx - half)

theorem BoolTree.getHalf_ofFn (f : Nat → Bool) :
    ∀ (d base idx : Nat), idx < 2 ^ (d + 1) →
      (BoolTree.ofFn f (d + 1) base).getHalf (2 ^ d) idx = f (base + idx) := by
  intro d; induction d with
  | zero =>
    intro base idx hlt
    simp only [BoolTree.ofFn, BoolTree.getHalf, Nat.pow_zero]
    by_cases h : idx < 1
    · have : idx = 0 := by omega
      subst this; simp
    · have : idx = 1 := by simp at hlt; omega
      subst this; simp
  | succ d ih =>
    intro base idx hlt
    have hdiv : 2 ^ (d + 1) / 2 = 2 ^ d := by
      rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
    change (if idx < 2 ^ (d + 1) then
        (BoolTree.ofFn f (d + 1) base).getHalf (2 ^ (d + 1) / 2) idx
      else
        (BoolTree.ofFn f (d + 1) (base + 2 ^ (d + 1))).getHalf (2 ^ (d + 1) / 2) (idx - 2 ^ (d + 1))) = f (base + idx)
    rw [hdiv]
    by_cases h : idx < 2 ^ (d + 1)
    · simp only [h, ↓reduceIte]; exact ih base idx h
    · simp only [h, ↓reduceIte]
      have hsub : idx - 2 ^ (d + 1) < 2 ^ (d + 1) := by
        have hpow : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        omega
      rw [ih (base + 2 ^ (d + 1)) (idx - 2 ^ (d + 1)) hsub]; congr 1; omega

def qrTree10 (p : Nat) : BoolTree := BoolTree.ofFn (isQRBool p) 10 0

def qrGet10 (T : BoolTree) (r : Nat) : Bool := T.getHalf 512 r

theorem qrTree10_get_iff {p r : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1) (hr1024 : r < 1024) :
    qrGet10 (qrTree10 p) r = true ↔ IsQR p r := by
  unfold qrGet10 qrTree10
  have hget := BoolTree.getHalf_ofFn (isQRBool p) 9 0 r (by omega)
  rw [Nat.zero_add] at hget
  change (BoolTree.ofFn (isQRBool p) 10 0).getHalf (2 ^ 9) r = true ↔ IsQR p r
  rw [hget, isQRBool_eq_true_iff hp hodd]

def peelIndep (adj : Nat → Nat → Bool) : Nat → List Nat → List Nat
  | 0, V => V
  | _ + 1, [] => []
  | fuel + 1, x :: xs =>
      (xs.filter (fun y => adj x y)) ++ peelIndep adj fuel (xs.filter (fun y => !adj x y))

theorem filter_len_partition {α : Type} (p : α → Bool) :
    ∀ L : List α, (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  intro L; induction L with
  | nil => simp
  | cons a t ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega

theorem peelIndep_drops_at_most_one (adj : Nat → Nat → Bool) :
    ∀ (fuel : Nat) (V B : List Nat),
      V.length ≤ fuel → B.Nodup → (∀ b ∈ B, b ∈ V) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) →
      ∃ B' : List Nat, B'.Nodup ∧ (∀ b ∈ B', b ∈ B) ∧
        (∀ b ∈ B', b ∈ peelIndep adj fuel V) ∧ B.length ≤ B'.length + 1 := by
  intro fuel; induction fuel with
  | zero =>
    intro V B hlen hnd hsub _
    have hV : V = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hV; exact ⟨B, hnd, fun _ h => h, hsub, by omega⟩
  | succ fuel ih =>
    intro V B hlen hnd hsub hadj
    cases V with
    | nil => exact ⟨B, hnd, fun _ h => h, hsub, by omega⟩
    | cons x xs =>
      simp only [peelIndep]
      by_cases hx : x ∈ B
      · refine ⟨B.erase x, hnd.erase x, fun b hb => List.mem_of_mem_erase hb, ?_, ?_⟩
        · intro b hb
          have hne : b ≠ x := ne_of_mem_erase_nodup hnd hb
          have hbB : b ∈ B := List.mem_of_mem_erase hb
          have hbxs : b ∈ xs := by
            rcases List.mem_cons.mp (hsub b hbB) with rfl | h
            · exact absurd rfl hne
            · exact h
          exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hbxs, hadj x hx b hbB hne.symm⟩))
        · have hlenE := List.length_erase_of_mem hx
          have hpos : 0 < B.length := List.length_pos_of_mem hx
          omega
      · let B1 := B.filter (fun y => adj x y)
        let B2 := B.filter (fun y => !adj x y)
        have hB2_sub : ∀ b ∈ B2, b ∈ xs.filter (fun y => !adj x y) := by
          intro b hb; have hb' := List.mem_filter.mp hb
          have hbxs : b ∈ xs := by
            rcases List.mem_cons.mp (hsub b hb'.1) with rfl | h
            · exact absurd hb'.1 hx
            · exact h
          exact List.mem_filter.mpr ⟨hbxs, hb'.2⟩
        have hxs_len : (xs.filter (fun y => !adj x y)).length ≤ fuel := by
          have h1 := List.length_filter_le (fun y => !adj x y) xs
          simp only [List.length_cons] at hlen; omega
        obtain ⟨B2', hB2'nd, hB2'subB2, hB2'in, hB2'len⟩ :=
          ih (xs.filter (fun y => !adj x y)) B2 hxs_len (hnd.filter _) hB2_sub
            (fun a ha b hb hab => hadj a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hab)
        refine ⟨B1 ++ B2', ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnd.filter _, hB2'nd, fun a ha b hb hab => ?_⟩
          subst hab
          have ha1 := (List.mem_filter.mp ha).2
          have ha2 := (List.mem_filter.mp (hB2'subB2 a hb)).2
          rw [ha1] at ha2; cases ha2
        · intro b hb
          rcases List.mem_append.mp hb with hb1 | hb2
          · exact (List.mem_filter.mp hb1).1
          · exact (List.mem_filter.mp (hB2'subB2 b hb2)).1
        · intro b hb
          rcases List.mem_append.mp hb with hb1 | hb2
          · have hb1' := List.mem_filter.mp hb1
            have hbxs : b ∈ xs := by
              rcases List.mem_cons.mp (hsub b hb1'.1) with rfl | h
              · exact absurd hb1'.1 hx
              · exact h
            exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hbxs, hb1'.2⟩))
          · exact List.mem_append.mpr (Or.inr (hB2'in b hb2))
        · rw [List.length_append]
          have hpart := filter_len_partition (fun y => adj x y) B
          dsimp only [B1, B2] at hB2'len ⊢; omega

def peelK (adj : Nat → Nat → Bool) : Nat → List Nat → List Nat
  | 0, V => V
  | k + 1, V => match V with | [] => [] | _ => peelK adj k (peelIndep adj V.length V)

theorem peelK_hits_clique (adj : Nat → Nat → Bool) :
    ∀ (m : Nat) (V B : List Nat),
      B.Nodup → (∀ b ∈ B, b ∈ V) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) →
      m < B.length → ∃ v ∈ peelK adj m V, v ∈ B := by
  intro m; induction m with
  | zero =>
    intro V B _ hsub _ hpos
    cases B with
    | nil => simp at hpos
    | cons b _ => exact ⟨b, hsub b (List.mem_cons_self ..), List.mem_cons_self ..⟩
  | succ m ih =>
    intro V B hnd hsub hadj hlt
    cases V with
    | nil =>
      cases B with
      | nil => simp at hlt
      | cons b _ => exact absurd (hsub b (List.mem_cons_self ..)) (by simp)
    | cons x xs =>
      simp only [peelK]
      obtain ⟨B', hB'nd, hB'subB, hB'in, hB'len⟩ :=
        peelIndep_drops_at_most_one adj (x :: xs).length (x :: xs) B (Nat.le_refl _) hnd hsub hadj
      obtain ⟨v, hvP, hvB'⟩ :=
        ih (peelIndep adj (x :: xs).length (x :: xs)) B' hB'nd hB'in
          (fun a ha b hb hab => hadj a (hB'subB a ha) b (hB'subB b hb) hab) (by omega)
      exact ⟨v, hvP, hB'subB v hvB'⟩

def scanPeel (adj : Nat → Nat → Bool) (step : List Nat → Bool) : List Nat → List Nat → Bool
  | [], _ => false
  | v :: vs, avail =>
      let avail' := avail.erase v
      step (avail'.filter (fun u => adj v u)) || scanPeel adj step vs avail'

def hasCliquePeel (adj : Nat → Nat → Bool) : Nat → List Nat → Bool
  | 0, _ => true
  | k + 1, V => match peelK adj k V with | [] => false | R => scanPeel adj (hasCliquePeel adj k) R V

theorem scanPeel_sound (adj : Nat → Nat → Bool) (step : List Nat → Bool) (k : Nat)
    (hstep : ∀ (L B : List Nat), B.Nodup → (∀ b ∈ B, b ∈ L) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) → k ≤ B.length → step L = true) :
    ∀ (R avail B : List Nat),
      B.Nodup → (∀ b ∈ B, b ∈ avail) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) →
      k + 1 ≤ B.length → (∃ v ∈ R, v ∈ B) → scanPeel adj step R avail = true := by
  intro R; induction R with
  | nil => intro _ _ _ _ _ _ ⟨_, h, _⟩; cases h
  | cons v vs ih =>
    intro avail B hnd hsub hadj hk ⟨w, hwR, hwB⟩
    unfold scanPeel; rw [Bool.or_eq_true]
    by_cases hvB : v ∈ B
    · left
      refine hstep (avail.erase v |>.filter (fun u => adj v u)) (B.erase v) (hnd.erase v) ?_ ?_ ?_
      · intro b hb
        have hne : b ≠ v := ne_of_mem_erase_nodup hnd hb
        have hbB : b ∈ B := List.mem_of_mem_erase hb
        exact List.mem_filter.mpr ⟨(List.mem_erase_of_ne hne).mpr (hsub b hbB), hadj v hvB b hbB hne.symm⟩
      · intro a ha b hb hab
        exact hadj a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb) hab
      · have := List.length_erase_of_mem hvB; omega
    · right
      have hwvs : w ∈ vs := by
        rcases List.mem_cons.mp hwR with rfl | h
        · exact absurd hwB hvB
        · exact h
      refine ih (avail.erase v) B hnd ?_ hadj hk ⟨w, hwvs, hwB⟩
      intro b hb; exact (List.mem_erase_of_ne (fun h => hvB (by rw [← h]; exact hb))).mpr (hsub b hb)

theorem clique_mem_imp_hasCliquePeel (adj : Nat → Nat → Bool) :
    ∀ (k : Nat) (V B : List Nat),
      B.Nodup → (∀ b ∈ B, b ∈ V) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) →
      k ≤ B.length → hasCliquePeel adj k V = true := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _; rfl
  | succ k ih =>
    intro V B hnd hsub hadj hk
    unfold hasCliquePeel
    obtain ⟨v, hvR, hvB⟩ := peelK_hits_clique adj k V B hnd hsub hadj (by omega)
    cases hR : peelK adj k V with
    | nil => rw [hR] at hvR; cases hvR
    | cons r rs =>
      rw [hR] at hvR
      exact scanPeel_sound adj (hasCliquePeel adj k) k ih (r :: rs) V B hnd hsub hadj hk ⟨v, hvR, hvB⟩

theorem sqDiffFree_translate {p t : Nat} (hp : 0 < p) {A : List Nat}
    (hA : IsSqDiffFree p A) : IsSqDiffFree p (A.map (fun x => (x + t) % p)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine nodup_map_of_injOn hA.1.1 ?_
    intro x hx y hy hxy; exact mod_add_cancel_right hp (hA.1.2 x hx) (hA.1.2 y hy) hxy
  · intro u hu; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hp
  · intro u hu v hv huv
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huv (by rw [h])
    have hdiff : ((x + t) % p + p - (y + t) % p) % p = (x + p - y) % p := by
      have hxlt := hA.1.2 x hx; have hylt := hA.1.2 y hy
      have hxt := Nat.mod_lt (x + t) hp; have hyt := Nat.mod_lt (y + t) hp
      have hL : (((x + t) % p + p - (y + t) % p) + (y + t) % p) % p = (x + t) % p := by
        rw [show ((x + t) % p + p - (y + t) % p) + (y + t) % p = (x + t) % p + p by omega,
            Nat.add_mod_right, Nat.mod_mod]
      have hR : ((x + p - y) + (y + t)) % p = (x + t) % p := by
        rw [show (x + p - y) + (y + t) = (x + t) + p by omega, Nat.add_mod_right]
      have hsame : (((x + t) % p + p - (y + t) % p) % p + (y + t)) % p =
                   ((x + p - y) % p + (y + t)) % p := by
        calc (((x + t) % p + p - (y + t) % p) % p + (y + t)) % p
            = ((((x + t) % p + p - (y + t) % p) % p) % p + (y + t) % p) % p := Nat.add_mod _ _ p
          _ = (((x + t) % p + p - (y + t) % p) % p + ((y + t) % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
          _ = (((x + t) % p + p - (y + t) % p) + (y + t) % p) % p := (Nat.add_mod _ _ p).symm
          _ = (x + t) % p := hL
          _ = ((x + p - y) + (y + t)) % p := hR.symm
          _ = ((x + p - y) % p + (y + t) % p) % p := Nat.add_mod _ _ p
          _ = (((x + p - y) % p) % p + (y + t) % p) % p := by rw [Nat.mod_mod]
          _ = ((x + p - y) % p + (y + t)) % p := (Nat.add_mod _ _ p).symm
      exact mod_add_cancel_right hp (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hsame
    rw [hdiff]; exact hA.2 x hx y hy hxy

theorem sqDiffFree_scale_qr {p r : Nat} (hp : IsPrimeNat p) (hr : IsQR p r) {A : List Nat}
    (hA : IsSqDiffFree p A) : IsSqDiffFree p (A.map (fun x => (r * x) % p)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  obtain ⟨ri, _, hrinv⟩ := prime_exists_inv hp hr.1
  have hri_qr : IsQR p ri := by
    have hri0 : ri % p ≠ 0 := by
      intro h0; have : (r * ri) % p = 0 := by rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
      omega
    obtain ⟨hr0, x, _, hx⟩ := hr
    have hx0 : x % p ≠ 0 := by
      intro h0; have : (x * x) % p = 0 := by rw [Nat.mul_mod, h0]; simp
      omega
    obtain ⟨xi, _, hxinv⟩ := prime_exists_inv hp hx0
    refine ⟨hri0, xi % p, Nat.mod_lt _ hp_pos, ?_⟩
    have hmul : (r * ((xi * xi) % p)) % p = (r * (ri % p)) % p := by
      have hL : (r * ((xi * xi) % p)) % p = (((x * xi) % p) * ((x * xi) % p)) % p := by
        have hA' : (r * ((xi * xi) % p)) % p = (x * x * (xi * xi)) % p := by
          calc (r * ((xi * xi) % p)) % p
              = (r % p * (((xi * xi) % p) % p)) % p := Nat.mul_mod _ _ p
            _ = ((x * x) % p * ((xi * xi) % p)) % p := by rw [Nat.mod_mod, hx]
            _ = (x * x * (xi * xi)) % p := (Nat.mul_mod _ _ p).symm
        have hB' : x * x * (xi * xi) = (x * xi) * (x * xi) := by grind
        rw [hA', hB', Nat.mul_mod (x * xi) (x * xi)]
      rw [hL, hxinv]
      have hR : (r * (ri % p)) % p = (r * ri) % p := by
        rw [Nat.mul_mod r (ri % p), Nat.mod_mod, ← Nat.mul_mod]
      rw [hR, hrinv, Nat.one_mul, Nat.mod_eq_of_lt (by have := hp.1; omega)]
    have hxi_eq := prime_mul_cancel_left hp hr0 (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) hmul
    rw [Nat.mul_mod (xi % p), Nat.mod_mod, ← Nat.mul_mod, hxi_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine nodup_map_of_injOn hA.1.1 ?_
    intro x hx y hy hxy; exact prime_mul_cancel_left hp hr.1 (hA.1.2 x hx) (hA.1.2 y hy) hxy
  · intro u hu; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hp_pos
  · intro u hu v hv huv hqr
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huv (by rw [h])
    have hdiff : ((r * x) % p + p - (r * y) % p) % p = (r * ((x + p - y) % p)) % p := by
      have hxlt := hA.1.2 x hx; have hylt := hA.1.2 y hy
      have hrx := Nat.mod_lt (r * x) hp_pos; have hry := Nat.mod_lt (r * y) hp_pos
      have hL : (((r * x) % p + p - (r * y) % p) + (r * y) % p) % p = (r * x) % p := by
        rw [show ((r * x) % p + p - (r * y) % p) + (r * y) % p = (r * x) % p + p by omega,
            Nat.add_mod_right, Nat.mod_mod]
      have hR : (r * (x + p - y) + r * y) % p = (r * x) % p := by
        have hid : r * (x + p - y) + r * y = r * x + r * p := by
          have h1 : r * (x + p - y) + r * y = r * (x + p) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          rw [Nat.mul_add] at h1; omega
        rw [hid, Nat.add_mul_mod_self_right]
      have hsame : (((r * x) % p + p - (r * y) % p) % p + r * y) % p =
                   ((r * ((x + p - y) % p)) % p + r * y) % p := by
        have hLHS : (((r * x) % p + p - (r * y) % p) % p + r * y) % p = (r * x) % p := by
          calc (((r * x) % p + p - (r * y) % p) % p + r * y) % p
              = ((((r * x) % p + p - (r * y) % p) % p) % p + (r * y) % p) % p := Nat.add_mod _ _ p
            _ = (((r * x) % p + p - (r * y) % p) % p + ((r * y) % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
            _ = (((r * x) % p + p - (r * y) % p) + (r * y) % p) % p := (Nat.add_mod _ _ p).symm
            _ = (r * x) % p := hL
        have hRHS : ((r * ((x + p - y) % p)) % p + r * y) % p = (r * x) % p := by
          have hrm : (r * ((x + p - y) % p)) % p = (r * (x + p - y)) % p := by
            rw [Nat.mul_mod r ((x + p - y) % p), Nat.mod_mod, ← Nat.mul_mod]
          rw [hrm, Nat.add_mod ((r * (x + p - y)) % p), Nat.mod_mod, ← Nat.add_mod, hR]
        rw [hLHS, hRHS]
      exact mod_add_cancel_right hp_pos (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) hsame
    rw [hdiff] at hqr
    have hprod := qr_mul_qr_is_qr hp hri_qr hqr
    have hcancel : (ri * ((r * ((x + p - y) % p)) % p)) % p = (x + p - y) % p := by
      calc (ri * ((r * ((x + p - y) % p)) % p)) % p
          = (ri % p * (((r * ((x + p - y) % p)) % p) % p)) % p := Nat.mul_mod _ _ p
        _ = (ri % p * ((r * ((x + p - y) % p)) % p)) % p := by rw [Nat.mod_mod]
        _ = (ri * (r * ((x + p - y) % p))) % p := (Nat.mul_mod _ _ p).symm
        _ = ((r * ri) * ((x + p - y) % p)) % p := by rw [← Nat.mul_assoc, Nat.mul_comm ri r]
        _ = ((r * ri) % p * (((x + p - y) % p) % p)) % p := Nat.mul_mod _ _ p
        _ = (1 * ((x + p - y) % p)) % p := by rw [hrinv, Nat.mod_mod]
        _ = (x + p - y) % p := by rw [Nat.one_mul, Nat.mod_mod]
    rw [hcancel] at hprod; exact hA.2 x hx y hy hxy hprod

def commonQNRsTree10 (p : Nat) (T : BoolTree) (g : Nat) : List Nat :=
  (List.range p).filter (fun x => x != 0 && x != g && !qrGet10 T x && !qrGet10 T (if g ≤ x then x - g else x + p - g))

def qnrAdjTree10 (p : Nat) (T : BoolTree) (a b : Nat) : Bool :=
  !qrGet10 T (if b ≤ a then a - b else a + p - b) &&
  !qrGet10 T (if a ≤ b then b - a else b + p - a)

def isSqFreeWitnessTree10 (p : Nat) (T : BoolTree) (W : List Nat) : Bool :=
  W.Nodup && W.all (fun a => a < p) &&
  W.all (fun a => W.all (fun b => if a == b then true else !qrGet10 T ((a + p - b) % p)))

def isQNRTree10 (p : Nat) (T : BoolTree) (g : Nat) : Bool :=
  (g % p != 0) && !qrGet10 T g

theorem sqDiffFree_length_le_of_no_clique_peel10 {p g k : Nat}
    (hp : IsPrimeNat p) (hodd : p % 2 = 1) (hp1024 : p ≤ 1024)
    (hg : IsQNR p g) (hglt : g < p)
    (hno : let T := qrTree10 p; hasCliquePeel (qnrAdjTree10 p T) k (commonQNRsTree10 p T g) = false)
    (A : List Nat) (hA : IsSqDiffFree p A) : A.length ≤ k + 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  by_cases hlen : A.length ≤ 1
  · omega
  · cases A with
    | nil => simp at hlen
    | cons a0 rest =>
      cases rest with
      | nil => simp at hlen
      | cons a1 rest' =>
        have ha0lt : a0 < p := hA.1.2 a0 (List.mem_cons_self ..)
        have ha1lt : a1 < p := hA.1.2 a1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hne01 : a1 ≠ a0 := by
          have hnd := (List.nodup_cons.mp hA.1.1).1
          intro h; subst h; exact hnd (List.mem_cons_self ..)
        let A1 := (a0 :: a1 :: rest').map (fun x => (x + (p - a0)) % p)
        have hA1 : IsSqDiffFree p A1 := sqDiffFree_translate hp_pos hA
        have h0_mem : 0 ∈ A1 := List.mem_map.mpr ⟨a0, List.mem_cons_self .., by
          rw [Nat.add_sub_of_le (by omega), Nat.mod_self]⟩
        let d := (a1 + (p - a0)) % p
        have hd_mem : d ∈ A1 := List.mem_map.mpr ⟨a1, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
        have hd0 : d % p ≠ 0 := by
          rw [Nat.mod_mod]; intro h0
          by_cases hle : a0 ≤ a1
          · have : (a1 + (p - a0)) % p = a1 - a0 := by
              rw [show a1 + (p - a0) = (a1 - a0) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
        have hd_ne0 : d ≠ 0 := by intro h; rw [h, Nat.zero_mod] at hd0; exact hd0 rfl
        have hd_qnr : IsQNR p d := by
          refine ⟨hd0, fun hsq => ?_⟩
          have hd_eq : (d + p - 0) % p = d := by
            rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)]
          exact hA1.2 d hd_mem 0 h0_mem hd_ne0 (by rw [hd_eq]; exact ⟨hd0, hsq⟩)
        obtain ⟨di, _, hdi_inv⟩ := prime_exists_inv hp hd0
        have hdi_qnr : IsQNR p di := inv_qnr_is_qnr hp hd_qnr hdi_inv
        let r := (g * di) % p
        have hr_qr : IsQR p r := qnr_mul_qnr_is_qr hp hodd hg hdi_qnr
        let A2 := A1.map (fun x => (r * x) % p)
        have hA2 : IsSqDiffFree p A2 := sqDiffFree_scale_qr hp hr_qr hA1
        have h0_A2 : 0 ∈ A2 := List.mem_map.mpr ⟨0, h0_mem, by simp⟩
        have hg_A2 : g ∈ A2 := List.mem_map.mpr ⟨d, hd_mem, by
          calc (r * d) % p = (((g * di) % p) * d) % p := rfl
            _ = (((g * di) % p) % p * (d % p)) % p := Nat.mul_mod _ _ p
            _ = ((g * di) % p * (d % p)) % p := by rw [Nat.mod_mod]
            _ = ((g * di) * d) % p := (Nat.mul_mod _ _ p).symm
            _ = (g * (d * di)) % p := by rw [Nat.mul_assoc, Nat.mul_comm di d]
            _ = (g % p * ((d * di) % p)) % p := Nat.mul_mod _ _ p
            _ = (g % p * 1) % p := by rw [hdi_inv]
            _ = g := by rw [Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hglt]⟩
        have hg_ne0 : g ≠ 0 := by intro h; have h0 := hg.1; rw [h, Nat.zero_mod] at h0; exact h0 rfl
        let T := qrTree10 p
        let B := (A2.erase 0).erase g
        have hB_nd : B.Nodup := List.Nodup.erase g (List.Nodup.erase 0 hA2.1.1)
        have hB_sub : ∀ b ∈ B, b ∈ commonQNRsTree10 p T g := by
          intro b hb
          have hbg : b ≠ g := ne_of_mem_erase_nodup (List.Nodup.erase 0 hA2.1.1) hb
          have hb1 : b ∈ A2.erase 0 := List.mem_of_mem_erase hb
          have hb0 : b ≠ 0 := ne_of_mem_erase_nodup hA2.1.1 hb1
          have hbA2 : b ∈ A2 := List.mem_of_mem_erase hb1
          have hblt : b < p := hA2.1.2 b hbA2
          have hb_nqr : ¬ IsQR p b := by
            have h1 := hA2.2 b hbA2 0 h0_A2 hb0
            have h2 : (b + p - 0) % p = b := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hblt]
            rwa [h2] at h1
          have hbg_nqr : ¬ IsQR p ((b + p - g) % p) := hA2.2 b hbA2 g hg_A2 hbg
          unfold commonQNRsTree10; rw [List.mem_filter]
          refine ⟨List.mem_range.mpr hblt, ?_⟩
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
          refine ⟨⟨⟨hb0, hbg⟩, ?_⟩, ?_⟩
          · cases hq : qrGet10 T b
            · rfl
            · exact absurd ((qrTree10_get_iff hp hodd (by omega)).mp hq) hb_nqr
          · have hdiff_eq : (if g ≤ b then b - g else b + p - g) = (b + p - g) % p := by
              by_cases hgb : g ≤ b
              · simp only [hgb, ↓reduceIte]
                rw [show b + p - g = (b - g) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · simp only [hgb, ↓reduceIte]; exact (Nat.mod_eq_of_lt (by omega)).symm
            rw [hdiff_eq]
            cases hq : qrGet10 T ((b + p - g) % p)
            · rfl
            · have hmlt := Nat.mod_lt (b + p - g) hp_pos
              exact absurd ((qrTree10_get_iff hp hodd (by omega)).mp hq) hbg_nqr
        have hB_adj : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → qnrAdjTree10 p T a b = true := by
          intro a ha b hb hab
          have haA2 : a ∈ A2 := List.mem_of_mem_erase (List.mem_of_mem_erase ha)
          have hbA2 : b ∈ A2 := List.mem_of_mem_erase (List.mem_of_mem_erase hb)
          have halt : a < p := hA2.1.2 a haA2
          have hblt : b < p := hA2.1.2 b hbA2
          unfold qnrAdjTree10; rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
          constructor
          · have hd1 : (if b ≤ a then a - b else a + p - b) = (a + p - b) % p := by
              by_cases hba : b ≤ a
              · simp only [hba, ↓reduceIte]
                rw [show a + p - b = (a - b) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · simp only [hba, ↓reduceIte]; exact (Nat.mod_eq_of_lt (by omega)).symm
            rw [hd1]
            cases hq : qrGet10 T ((a + p - b) % p)
            · rfl
            · have hmlt := Nat.mod_lt (a + p - b) hp_pos
              exact absurd ((qrTree10_get_iff hp hodd (by omega)).mp hq) (hA2.2 a haA2 b hbA2 hab)
          · have hd2 : (if a ≤ b then b - a else b + p - a) = (b + p - a) % p := by
              by_cases hab' : a ≤ b
              · simp only [hab', ↓reduceIte]
                rw [show b + p - a = (b - a) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · simp only [hab', ↓reduceIte]; exact (Nat.mod_eq_of_lt (by omega)).symm
            rw [hd2]
            cases hq : qrGet10 T ((b + p - a) % p)
            · rfl
            · have hmlt := Nat.mod_lt (b + p - a) hp_pos
              exact absurd ((qrTree10_get_iff hp hodd (by omega)).mp hq) (hA2.2 b hbA2 a haA2 hab.symm)
        have hB_len : B.length + 2 = (a0 :: a1 :: rest').length := by
          have hlen2 : A2.length = (a0 :: a1 :: rest').length := by simp [A2, A1]
          have hg_er : g ∈ A2.erase 0 := (List.mem_erase_of_ne hg_ne0).mpr hg_A2
          have h1 : (A2.erase 0).length = A2.length - 1 := List.length_erase_of_mem h0_A2
          have h2 : B.length = (A2.erase 0).length - 1 := List.length_erase_of_mem hg_er
          have hpos : 2 ≤ A2.length := by rw [hlen2]; simp
          omega
        by_cases hgt : k ≤ B.length
        · have htrue := clique_mem_imp_hasCliquePeel (qnrAdjTree10 p T) k (commonQNRsTree10 p T g) B hB_nd hB_sub hB_adj hgt
          dsimp only at hno; rw [hno] at htrue; cases htrue
        · omega

def checkPaleyPrimePeel10 (p g m : Nat) (W : List Nat) : Bool :=
  let T := qrTree10 p
  isPrimeBool p && (p % 2 == 1) && (p ≤ 1024) && (g < p) && (1 ≤ m) &&
  isQNRTree10 p T g && isSqFreeWitnessTree10 p T W && (W.length == m) &&
  !hasCliquePeel (qnrAdjTree10 p T) (m - 1) (commonQNRsTree10 p T g)

theorem exact_sarkozy_of_check10 {p g m : Nat} {W : List Nat}
    (h : checkPaleyPrimePeel10 p g m W = true) :
    (IsSqDiffFree p W ∧ W.length = m) ∧ (∀ A : List Nat, IsSqDiffFree p A → A.length ≤ m) := by
  unfold checkPaleyPrimePeel10 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  have hp' := isPrimeNat_of_bool h.1.1.1.1.1.1.1.1
  have hodd := h.1.1.1.1.1.1.1.2
  have hp1024 := h.1.1.1.1.1.1.2
  have hglt := h.1.1.1.1.1.2
  have hm1 := h.1.1.1.1.2
  have hp_pos : 0 < p := by have := hp'.1; omega
  have hg' : IsQNR p g := by
    have hg := h.1.1.1.2; unfold isQNRTree10 at hg
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hg
    refine ⟨hg.1, fun hsq => ?_⟩
    have ht := (qrTree10_get_iff hp' hodd (by omega)).mpr ⟨hg.1, hsq⟩
    rw [hg.2] at ht; cases ht
  have hW' : IsSqDiffFree p W := by
    have hW := h.1.1.2; unfold isSqFreeWitnessTree10 at hW
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hW
    refine ⟨⟨hW.1.1, hW.1.2⟩, fun a ha b hb hab hqr => ?_⟩
    have hall := hW.2 a ha b hb
    have hbeq : (a == b) = false := beq_false_of_ne hab
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hall
    have hmlt := Nat.mod_lt (a + p - b) hp_pos
    have ht := (qrTree10_get_iff hp' hodd (by omega)).mpr hqr
    rw [hall] at ht; cases ht
  refine ⟨⟨hW', h.1.2⟩, fun A hA => ?_⟩
  have hle := sqDiffFree_length_le_of_no_clique_peel10 hp' hodd hp1024 hg' hglt h.2 A hA
  omega

-- Paley–Sárközy exact closures `paley_449_exact..paley_521_exact` live in `UncondCrowns/PaleyPrimes449to521.lean`!

/-! ### Part 4 (`F12` / `M31`): Unified ALL-`C_{4k+1}` (`k ≥ 4`) `D = 4` Family + 3 True `D = 8` World Records -/

def Close (n k a b : Nat) : Prop :=
  (a ≤ b + k ∧ b ≤ a + k) ∨ a + n ≤ b + k ∨ b + n ≤ a + k

def CycleNear (n : Nat) (a b : Fin n) : Prop :=
  a = b ∨ (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val

def HasCycleStrongPowIndep (n p N : Nat) : Prop :=
  ∃ f : Fin N → (Fin p → Fin n),
    ∀ i j : Fin N, i ≠ j → ¬ (∀ t : Fin p, CycleNear n (f i t) (f j t))

def Wide (n M s : Nat) : Prop :=
  4 * M ≤ n * s ∧ n * s ≤ (n - 4) * M

theorem cycleNear_implies_close {n : Nat} (a b : Fin n) (h : CycleNear n a b) :
    Close n 1 a.val b.val := by
  have ha := a.isLt; have hb := b.isLt
  rcases h with h | h | h
  · subst h; exact Or.inl ⟨by omega, by omega⟩
  · unfold Close; by_cases hwrap : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at h; omega
    · rw [show a.val + 1 = n by omega, Nat.mod_self] at h; omega
  · unfold Close; by_cases hwrap : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at h; omega
    · rw [show b.val + 1 = n by omega, Nat.mod_self] at h; omega

theorem close_symm {n k a b : Nat} (h : Close n k a b) : Close n k b a := by
  unfold Close at *; omega

theorem syndrome_close {n u v z t : Nat} (hn : 8 ≤ n)
    (hu : u < n) (hv : v < n) (hz : z < n) (ht : t < n)
    (h1 : Close n 1 u v) (h2 : Close n 1 ((2 * u + z) % n) ((2 * v + t) % n)) :
    Close n 3 z t := by
  have hlt1 : (2 * u + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hlt2 : (2 * v + t) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have heq1 : (2 * u + z) % n + n * ((2 * u + z) / n) = 2 * u + z := by
    have := Nat.div_add_mod (2 * u + z) n; omega
  have heq2 : (2 * v + t) % n + n * ((2 * v + t) / n) = 2 * v + t := by
    have := Nat.div_add_mod (2 * v + t) n; omega
  have hmod1_lt : (2 * u + z) % n < n := Nat.mod_lt _ (by omega)
  have hmod2_lt : (2 * v + t) % n < n := Nat.mod_lt _ (by omega)
  generalize (2 * u + z) / n = q1 at hlt1 heq1
  generalize (2 * v + t) / n = q2 at hlt2 heq2
  generalize (2 * u + z) % n = r1 at h2 heq1 hmod1_lt
  generalize (2 * v + t) % n = r2 at h2 heq2 hmod2_lt
  have hq1 : q1 = 0 ∨ q1 = 1 ∨ q1 = 2 := by omega
  have hq2 : q2 = 0 ∨ q2 = 1 ∨ q2 = 2 := by omega
  have h2n : n * 2 = 2 * n := Nat.mul_comm n 2
  unfold Close at *
  rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with rfl | rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, h2n] at heq1 heq2 <;>
    rcases h1 with ⟨_, _⟩ | _ | _ <;> rcases h2 with ⟨_, _⟩ | _ | _ <;> omega

theorem fiber_unique {n u v z : Nat} (hn : 5 ≤ n)
    (hu : u < n) (hv : v < n) (hz : z < n)
    (h1 : Close n 1 u v) (h2 : Close n 1 ((2 * u + z) % n) ((2 * v + z) % n)) :
    u = v := by
  have hlt1 : (2 * u + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hlt2 : (2 * v + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have heq1 : (2 * u + z) % n + n * ((2 * u + z) / n) = 2 * u + z := by
    have := Nat.div_add_mod (2 * u + z) n; omega
  have heq2 : (2 * v + z) % n + n * ((2 * v + z) / n) = 2 * v + z := by
    have := Nat.div_add_mod (2 * v + z) n; omega
  have hmod1_lt : (2 * u + z) % n < n := Nat.mod_lt _ (by omega)
  have hmod2_lt : (2 * v + z) % n < n := Nat.mod_lt _ (by omega)
  generalize (2 * u + z) / n = q1 at hlt1 heq1
  generalize (2 * v + z) / n = q2 at hlt2 heq2
  generalize (2 * u + z) % n = r1 at h2 heq1 hmod1_lt
  generalize (2 * v + z) % n = r2 at h2 heq2 hmod2_lt
  have hq1 : q1 = 0 ∨ q1 = 1 ∨ q1 = 2 := by omega
  have hq2 : q2 = 0 ∨ q2 = 1 ∨ q2 = 2 := by omega
  have h2n : n * 2 = 2 * n := Nat.mul_comm n 2
  unfold Close at *
  rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with rfl | rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, h2n] at heq1 heq2 <;>
    rcases h1 with ⟨_, _⟩ | _ | _ <;> rcases h2 with ⟨_, _⟩ | _ | _ <;> omega

theorem rounded_apart {n M r s : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hr : r < M) (hs_lt : s < M) (hs : Wide n M s) :
    ¬ Close n 3 (n * r / M) (n * ((r + s) % M) / M) := by
  unfold Wide at hs; unfold Close
  have ha_lo : (n * r / M) * M ≤ n * r := Nat.div_mul_le_self (n * r) M
  have ha_hi : n * r < (n * r / M + 1) * M := by
    have hmod := Nat.mod_lt (n * r) hM; have hdm := Nat.div_add_mod (n * r) M
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * r / M) M]; omega
  have hb_lo : (n * ((r + s) % M) / M) * M ≤ n * ((r + s) % M) := Nat.div_mul_le_self _ M
  have hb_hi : n * ((r + s) % M) < (n * ((r + s) % M) / M + 1) * M := by
    have hmod := Nat.mod_lt (n * ((r + s) % M)) hM; have hdm := Nat.div_add_mod (n * ((r + s) % M)) M
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * ((r + s) % M) / M) M]; omega
  generalize n * r / M = a at ha_lo ha_hi ⊢
  generalize n * ((r + s) % M) / M = b at hb_lo hb_hi ⊢
  by_cases hwrap : r + s < M
  · rw [Nat.mod_eq_of_lt hwrap, Nat.mul_add] at hb_lo hb_hi
    have h_ab : a + 4 ≤ b := by
      cases Nat.lt_or_ge b (a + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1) * M ≤ (a + 4) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + 4) * M = a * M + 4 * M := Nat.add_mul a 4 M; omega
    have h_ba : b + 4 ≤ a + n := by
      cases Nat.lt_or_ge (a + n) (b + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + n - 3) * M ≤ b * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + n - 3) * M = (a + 1) * M + (n - 4) * M := by rw [← Nat.add_mul]; congr 1; omega
        omega
    omega
  · have hmod : (r + s) % M = r + s - M := by
      calc (r + s) % M = ((r + s - M) + M) % M := congrArg (· % M) (by omega)
        _ = (r + s - M) % M := Nat.add_mod_right _ M
        _ = r + s - M := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hb_lo hb_hi
    have hdist : n * (r + s - M) + n * M = n * r + n * s := by
      rw [← Nat.mul_add, show (r + s - M) + M = r + s by omega, Nat.mul_add]
    have h_ba : b + 4 ≤ a := by
      cases Nat.lt_or_ge a (b + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + 1) * M + (n - 4) * M = (a + n - 3) * M := by rw [← Nat.add_mul]; congr 1; omega
        have h2 : (a + n - 3) * M ≤ (b + n) * M := Nat.mul_le_mul_right M (by omega)
        have h3 : (b + n) * M = b * M + n * M := Nat.add_mul b n M; omega
    have h_ab : a + 4 ≤ b + n := by
      cases Nat.lt_or_ge (b + n) (a + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1 + n) * M ≤ (a + 4) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (b + 1 + n) * M = (b + 1) * M + n * M := Nat.add_mul (b + 1) n M
        have h3 : (a + 4) * M = a * M + 4 * M := Nat.add_mul a 4 M; omega
    omega

theorem wide_neg_symm {n M c d : Nat} (hn : 9 ≤ n) (hM : 0 < M) (hd : d < M)
    (hw : Wide n M ((c * d) % M)) : Wide n M ((c * (M - d)) % M) := by
  let s := (c * d) % M
  have hs_pos : 0 < s := by
    unfold Wide at hw; by_cases h0 : s = 0
    · dsimp only [s] at h0; rw [h0, Nat.mul_zero] at hw; omega
    · omega
  have hs_lt : s < M := Nat.mod_lt _ hM
  have hmod_neg : (c * (M - d)) % M = M - s := by
    have hsum : c * (M - d) + c * d = c * M := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hq := Nat.div_add_mod (c * d) M
    have hrew : c * (M - d) = (M - s) + (c - c * d / M - 1) * M := by
      have hcd_le : c * d ≤ c * M := Nat.mul_le_mul_left c (by omega)
      have hdiv_lt : c * d / M < c := by
        cases Nat.lt_or_ge (c * d / M) c with
        | inl h => exact h
        | inr h =>
          exfalso
          have h1 : c * M ≤ (c * d / M) * M := Nat.mul_le_mul_right M h
          have h2 : M * (c * d / M) = (c * d / M) * M := Nat.mul_comm M _
          omega
      have h1 : (c - c * d / M - 1) * M + M + M * (c * d / M) = c * M := by
        have ha : (c - c * d / M - 1) * M + M = (c - c * d / M) * M := by
          rw [show (c - c * d / M - 1) * M + M = ((c - c * d / M - 1) + 1) * M by rw [Nat.add_mul, Nat.one_mul],
              show (c - c * d / M - 1) + 1 = c - c * d / M by omega]
        rw [ha, Nat.mul_comm M (c * d / M), ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      dsimp only [s] at hq ⊢; omega
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_neg]
  unfold Wide at hw ⊢
  change 4 * M ≤ n * s ∧ n * s ≤ (n - 4) * M at hw
  have hns : n * (M - s) + n * s = n * M := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have h4 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
  omega

theorem cyclic_quotient_packing_d4 {n M : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (c : Fin 2 → Nat)
    (hcov : ∀ d : Fin M, d.val ≠ 0 → ∃ k : Fin 2, Wide n M ((c k * d.val) % M)) :
    HasCycleStrongPowIndep n 4 (M * n ^ 2) := by
  have hn_pos : 0 < n := by omega
  let tag : Nat → Fin 2 → Nat := fun i k => n * ((c k * i) % M) / M
  have htag_lt : ∀ i k, tag i k < n := fun i k =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) hn_pos)
  let seed : Fin (M * n ^ 2) → Nat := fun m => m.val / n ^ 2
  let digit : Fin (M * n ^ 2) → Fin 2 → Nat := fun m k => (m.val / n ^ k.val) % n
  let enc : Fin (M * n ^ 2) → (Fin 4 → Fin n) := fun m j =>
    let k : Fin 2 := ⟨j.val / 2, by have := j.isLt; omega⟩
    if j.val % 2 = 0 then ⟨digit m k, Nat.mod_lt _ hn_pos⟩
    else ⟨(2 * digit m k + tag (seed m) k) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨enc, fun m1 m2 hne hall => ?_⟩
  have hseed1 : seed m1 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m1.isLt (Nat.mul_comm M (n ^ 2)))
  have hseed2 : seed m2 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m2.isLt (Nat.mul_comm M (n ^ 2)))
  have hblock : ∀ k : Fin 2,
      Close n 1 (digit m1 k) (digit m2 k) ∧
      Close n 1 ((2 * digit m1 k + tag (seed m1) k) % n) ((2 * digit m2 k + tag (seed m2) k) % n) := by
    intro k; have hk := k.isLt
    have hc0 := cycleNear_implies_close _ _ (hall ⟨2 * k.val, by omega⟩)
    have hc1 := cycleNear_implies_close _ _ (hall ⟨2 * k.val + 1, by omega⟩)
    dsimp only [enc] at hc0 hc1
    have hev : (2 * k.val) % 2 = 0 := by omega
    have hod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    have hd0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin 2) = k := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 2) = k := Fin.ext (by dsimp only; omega)
    simp only [hev, ↓reduceIte, hod] at hc0 hc1; rw [hd0] at hc0; rw [hd1] at hc1
    exact ⟨hc0, hc1⟩
  by_cases hseq : seed m1 = seed m2
  · have hdig : ∀ k : Fin 2, digit m1 k = digit m2 k := fun k => by
      have ⟨hb1, hb2⟩ := hblock k; rw [hseq] at hb2
      exact fiber_unique (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) hb1 hb2
    have hd0 := hdig ⟨0, by decide⟩; have hd1 := hdig ⟨1, by decide⟩
    dsimp only [digit, seed] at hd0 hd1 hseq
    simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hd0 hd1
    have hexp : ∀ x : Nat, x = (x % n) + n * ((x / n % n) + n * (x / n ^ 2)) := by
      intro x
      have e2 : x / n ^ 2 = x / n / n := by rw [Nat.pow_two, Nat.div_div_eq_div_mul]
      rw [e2, show (x / n % n) + n * (x / n / n) = x / n by rw [Nat.add_comm]; exact Nat.div_add_mod _ n,
          show (x % n) + n * (x / n) = x by rw [Nat.add_comm]; exact Nat.div_add_mod _ n]
    exact hne (Fin.ext (by rw [hexp m1.val, hexp m2.val, hd0, hd1, hseq]))
  · have hsep : ∀ i j : Nat, i < j → j < M → ∃ k : Fin 2, ¬ Close n 3 (tag i k) (tag j k) := by
      intro i j hij hjM
      obtain ⟨k, hk⟩ := hcov ⟨j - i, by omega⟩ (by dsimp only; omega)
      refine ⟨k, ?_⟩
      have hadd : (c k * j) % M = ((c k * i) % M + (c k * (j - i)) % M) % M := by
        calc (c k * j) % M = (c k * (i + (j - i))) % M := by congr 2; omega
          _ = ((c k * i) % M + (c k * (j - i)) % M) % M := by rw [Nat.mul_add, Nat.add_mod]
      dsimp only [tag]; rw [hadd]
      exact rounded_apart hn hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hk
    rcases Nat.lt_trichotomy (seed m1) (seed m2) with hlt | heq | hgt
    · obtain ⟨k, hnot⟩ := hsep (seed m1) (seed m2) hlt hseed2
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) (htag_lt _ k) hb1 hb2)
    · exact hseq heq
    · obtain ⟨k, hnot⟩ := hsep (seed m2) (seed m1) hgt hseed1
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) (htag_lt _ k) (close_symm hb1) (close_symm hb2))

/-- **CROWN THEOREM 4a (`F12` / `M31`): UNCONDITIONAL ALL-`C_{4k+1}` (`k ≥ 4`) `D = 4` SHANNON INFINITE FAMILY!**
    Covers EVERY odd cycle `n ≡ 1 (mod 4)` (`n ≥ 17`, ALL 4 residue classes mod 16: `16j+1, 16j+5, 16j+9, 16j+13`)
    — a `4×` denser unconditional infinite family than `C_{16j+1}`, strictly beating Hales `D = 2` for every `k ≥ 4`! -/
theorem shannon_c4k1_d4_infinite_family (k : Nat) (hk : 4 ≤ k) :
    HasCycleStrongPowIndep (4 * k + 1) 4 ((k * k + k / 4) * (4 * k + 1) ^ 2) ∧
    (4 * k * k + k) ^ 2 < (k * k + k / 4) * (4 * k + 1) ^ 2 := by
  let n := 4 * k + 1
  let M := k * k + k / 4
  have hM_pos : 0 < M := by
    have : 0 < k * k := Nat.mul_pos (by omega) (by omega); dsimp only [M]; omega
  have hwide_mid : ∀ s : Nat, k ≤ s → s ≤ M - k → Wide n M s := by
    intro s hlo hhi
    unfold Wide
    have h4M_le_nk : 4 * M ≤ n * k := by
      have hdiv : 4 * (k / 4) ≤ k := by omega
      dsimp only [M, n]; grind
    have h4M_plus : 4 * M + (n - 4) * M = n * M := by
      rw [← Nat.add_mul, show 4 + (n - 4) = n by dsimp only [n]; omega]
    have hnk_plus : n * (M - k) + n * k = n * M := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by
        have hkk : k ≤ k * k := by
          have := Nat.mul_le_mul_left k (show 1 ≤ k by omega); simpa using this
        dsimp only [M]; omega)]
    constructor
    · exact Nat.le_trans h4M_le_nk (Nat.mul_le_mul_left n hlo)
    · have h1 := Nat.mul_le_mul_left n hhi; omega
  constructor
  · refine cyclic_quotient_packing_d4 (n := n) (M := M) (by dsimp only [n]; omega) hM_pos
      (fun idx => if idx.val = 0 then 1 else k) ?_
    intro d hne
    have hdlt := d.isLt
    by_cases hmid : k ≤ d.val ∧ d.val ≤ M - k
    · refine ⟨⟨0, by decide⟩, ?_⟩
      simp only [↓reduceIte, Nat.one_mul, Nat.mod_eq_of_lt hdlt]
      exact hwide_mid d.val hmid.1 hmid.2
    · refine ⟨⟨1, by decide⟩, ?_⟩
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      by_cases hlo : d.val < k
      · have hkd_lo : k ≤ k * d.val := by
          have := Nat.mul_le_mul_left k (show 1 ≤ d.val by omega); simpa using this
        have hkd_hi : k * d.val ≤ M - k := by
          have h1 : k * d.val ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
          have h2 : k * (k - 1) + k = k * k := by
            rw [show k * (k - 1) + k = k * ((k - 1) + 1) by rw [Nat.mul_add, Nat.mul_one],
                show k - 1 + 1 = k by omega]
          dsimp only [M]; omega
        rw [Nat.mod_eq_of_lt (by omega)]
        exact hwide_mid (k * d.val) hkd_lo hkd_hi
      · let e := M - d.val
        have he_pos : 1 ≤ e := by dsimp only [e]; omega
        have he_lt : e < k := by dsimp only [e]; omega
        have hke_lo : k ≤ k * e := by
          have := Nat.mul_le_mul_left k he_pos; simpa using this
        have hke_hi : k * e ≤ M - k := by
          have h1 : k * e ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
          have h2 : k * (k - 1) + k = k * k := by
            rw [show k * (k - 1) + k = k * ((k - 1) + 1) by rw [Nat.mul_add, Nat.mul_one],
                show k - 1 + 1 = k by omega]
          dsimp only [M]; omega
        have hwe : Wide n M ((k * e) % M) := by
          rw [Nat.mod_eq_of_lt (by omega)]
          exact hwide_mid (k * e) hke_lo hke_hi
        have hsym := wide_neg_symm (by dsimp only [n]; omega) hM_pos (show e < M by dsimp only [e]; omega) hwe
        have heq : M - e = d.val := by dsimp only [e]; omega
        rwa [heq] at hsym
  · have hL : (4 * k * k + k) ^ 2 = (k * k) * (4 * k + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; grind
    have hR : (k * k + k / 4) * (4 * k + 1) ^ 2 =
              (k * k) * (4 * k + 1) ^ 2 + (k / 4) * (4 * k + 1) ^ 2 := Nat.add_mul ..
    rw [hL, hR]
    have hpos : 0 < (k / 4) * (4 * k + 1) ^ 2 :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    omega

theorem cyclic_quotient_packing_d8 {n M : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (c : Fin 4 → Nat)
    (hcov : ∀ d : Fin M, d.val ≠ 0 → ∃ k : Fin 4, Wide n M ((c k * d.val) % M)) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  have hn_pos : 0 < n := by omega
  let tag : Nat → Fin 4 → Nat := fun i k => n * ((c k * i) % M) / M
  have htag_lt : ∀ i k, tag i k < n := fun i k =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) hn_pos)
  let seed : Fin (M * n ^ 4) → Nat := fun m => m.val / n ^ 4
  let digit : Fin (M * n ^ 4) → Fin 4 → Nat := fun m k => (m.val / n ^ k.val) % n
  let enc : Fin (M * n ^ 4) → (Fin 8 → Fin n) := fun m j =>
    let k : Fin 4 := ⟨j.val / 2, by have := j.isLt; omega⟩
    if j.val % 2 = 0 then ⟨digit m k, Nat.mod_lt _ hn_pos⟩
    else ⟨(2 * digit m k + tag (seed m) k) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨enc, fun m1 m2 hne hall => ?_⟩
  have hseed1 : seed m1 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m1.isLt (Nat.mul_comm M (n ^ 4)))
  have hseed2 : seed m2 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m2.isLt (Nat.mul_comm M (n ^ 4)))
  have hblock : ∀ k : Fin 4,
      Close n 1 (digit m1 k) (digit m2 k) ∧
      Close n 1 ((2 * digit m1 k + tag (seed m1) k) % n) ((2 * digit m2 k + tag (seed m2) k) % n) := by
    intro k; have hk := k.isLt
    have hc0 := cycleNear_implies_close _ _ (hall ⟨2 * k.val, by omega⟩)
    have hc1 := cycleNear_implies_close _ _ (hall ⟨2 * k.val + 1, by omega⟩)
    dsimp only [enc] at hc0 hc1
    have hev : (2 * k.val) % 2 = 0 := by omega
    have hod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    have hd0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    simp only [hev, ↓reduceIte, hod] at hc0 hc1; rw [hd0] at hc0; rw [hd1] at hc1
    exact ⟨hc0, hc1⟩
  by_cases hseq : seed m1 = seed m2
  · have hdig : ∀ k : Fin 4, digit m1 k = digit m2 k := fun k => by
      have ⟨hb1, hb2⟩ := hblock k; rw [hseq] at hb2
      exact fiber_unique (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) hb1 hb2
    have hd0 := hdig ⟨0, by decide⟩; have hd1 := hdig ⟨1, by decide⟩
    have hd2 := hdig ⟨2, by decide⟩; have hd3 := hdig ⟨3, by decide⟩
    dsimp only [digit, seed] at hd0 hd1 hd2 hd3 hseq
    simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hd0 hd1
    have hexp : ∀ x : Nat,
        x = (x % n) + n * ((x / n % n) + n * ((x / n ^ 2 % n) + n * ((x / n ^ 3 % n) + n * (x / n ^ 4)))) := by
      intro x
      have e2 : x / n ^ 2 = x / n / n := by rw [Nat.pow_two, Nat.div_div_eq_div_mul]
      have e3 : x / n ^ 3 = x / n / n / n := by rw [show n ^ 3 = n ^ 2 * n from rfl, ← Nat.div_div_eq_div_mul, e2]
      have e4 : x / n ^ 4 = x / n / n / n / n := by rw [show n ^ 4 = n ^ 3 * n from rfl, ← Nat.div_div_eq_div_mul, e3]
      rw [e2, e3, e4]
      have h4 : (x / n / n / n % n) + n * (x / n / n / n / n) = x / n / n / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h3 : (x / n / n % n) + n * (x / n / n / n) = x / n / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h2 : (x / n % n) + n * (x / n / n) = x / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h1 : (x % n) + n * (x / n) = x := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      rw [h4, h3, h2, h1]
    exact hne (Fin.ext (by rw [hexp m1.val, hexp m2.val, hd0, hd1, hd2, hd3, hseq]))
  · have hsep : ∀ i j : Nat, i < j → j < M → ∃ k : Fin 4, ¬ Close n 3 (tag i k) (tag j k) := by
      intro i j hij hjM
      obtain ⟨k, hk⟩ := hcov ⟨j - i, by omega⟩ (by dsimp only; omega)
      refine ⟨k, ?_⟩
      have hadd : (c k * j) % M = ((c k * i) % M + (c k * (j - i)) % M) % M := by
        calc (c k * j) % M = (c k * (i + (j - i))) % M := by congr 2; omega
          _ = ((c k * i) % M + (c k * (j - i)) % M) % M := by rw [Nat.mul_add, Nat.add_mod]
      dsimp only [tag]; rw [hadd]
      exact rounded_apart hn hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hk
    rcases Nat.lt_trichotomy (seed m1) (seed m2) with hlt | heq | hgt
    · obtain ⟨k, hnot⟩ := hsep (seed m1) (seed m2) hlt hseed2
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) (htag_lt _ k) hb1 hb2)
    · exact hseq heq
    · obtain ⟨k, hnot⟩ := hsep (seed m2) (seed m1) hgt hseed1
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) (htag_lt _ k) (close_symm hb1) (close_symm hb2))

/-- Balanced binary-tree range checker (depth `log₂ len`, zero stack blowup in pure kernel!). -/
def checkWideTree (n M c1 c2 c3 lim : Nat) : Nat → Nat → Bool
  | 0, lo =>
      if lo ≤ lim then
        let ok (c : Nat) : Bool :=
          let s := (c * lo) % M
          4 * M ≤ n * s && n * s ≤ (n - 4) * M
        ok c1 || ok c2 || ok c3
      else true
  | depth + 1, lo =>
      if lim < lo then true
      else
        checkWideTree n M c1 c2 c3 lim depth lo &&
        checkWideTree n M c1 c2 c3 lim depth (lo + 2 ^ depth)

theorem checkWideTree_sound (n M c1 c2 c3 lim : Nat) :
    ∀ (depth lo : Nat), checkWideTree n M c1 c2 c3 lim depth lo = true →
    ∀ d : Nat, lo ≤ d → d < lo + 2 ^ depth → d ≤ lim →
      ∃ k : Fin 4, Wide n M (([1, c1, c2, c3][k.val]! * d) % M) := by
  intro depth; induction depth with
  | zero =>
    intro lo hchk d hlo hhi hlim
    have hdeq : d = lo := by simp at hhi; omega
    subst hdeq
    simp only [checkWideTree, hlim, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with (h1 | h2) | h3
    · exact ⟨⟨1, by decide⟩, h1⟩
    · exact ⟨⟨2, by decide⟩, h2⟩
    · exact ⟨⟨3, by decide⟩, h3⟩
  | succ depth ih =>
    intro lo hchk d hlo hhi hlim
    unfold checkWideTree at hchk
    have hnot : ¬ (lim < lo) := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true] at hchk
    have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [Nat.pow_succ]; omega
    by_cases hlt : d < lo + 2 ^ depth
    · exact ih lo hchk.1 d hlo hlt hlim
    · exact ih (lo + 2 ^ depth) hchk.2 d (by omega) (by omega) hlim

theorem packing_d8_of_tree {n M c1 c2 c3 lim depth : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hlim : 4 * M ≤ n * (lim + 1)) (hpow : lim < 1 + 2 ^ depth)
    (hchk : checkWideTree n M c1 c2 c3 lim depth 1 = true) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  apply cyclic_quotient_packing_d8 hn hM (fun k => [1, c1, c2, c3][k.val]!)
  intro d hne
  have hdlt := d.isLt
  by_cases hmid : 4 * M ≤ n * d.val ∧ n * d.val ≤ (n - 4) * M
  · refine ⟨⟨0, by decide⟩, ?_⟩
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
               Nat.one_mul, Nat.mod_eq_of_lt hdlt]
    exact hmid
  · by_cases hlo : n * d.val < 4 * M
    · have hd_le : d.val ≤ lim := by
        cases Nat.lt_or_ge lim d.val with
        | inr h => exact h
        | inl hgt => exfalso; have : n * (lim + 1) ≤ n * d.val := Nat.mul_le_mul_left n hgt; omega
      exact checkWideTree_sound n M c1 c2 c3 lim depth 1 hchk d.val (by omega) (by omega) hd_le
    · have hhi : (n - 4) * M < n * d.val := by omega
      let e := M - d.val
      have hne_lt : n * e < 4 * M := by
        have h1 : n * e + n * d.val = n * M := by rw [← Nat.mul_add, show e + d.val = M by dsimp only [e]; omega]
        have h2 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
        omega
      have he_le : e ≤ lim := by
        cases Nat.lt_or_ge lim e with
        | inr h => exact h
        | inl hgt => exfalso; have : n * (lim + 1) ≤ n * e := Nat.mul_le_mul_left n hgt; omega
      obtain ⟨k, hk⟩ := checkWideTree_sound n M c1 c2 c3 lim depth 1 hchk e (by dsimp only [e]; omega) (by omega) he_le
      refine ⟨k, ?_⟩
      have he_eq : M - e = d.val := by dsimp only [e]; omega
      have hsym := wide_neg_symm hn hM (show e < M by dsimp only [e]; omega) hk
      rwa [he_eq] at hsym

/-- **CROWN THEOREMS 4b–4d (`F12` / `M31`): 3 TRUE `D = 8` SHANNON CAPACITY WORLD RECORDS (`C₆₉, C₇₃, C₇₇`)!**
    Each strictly beats BOTH Hales `D = 2` AND our new `D = 4` `C_{4k+1}` infinite family (`M > M_{D=4}²`)! -/
theorem c69_shannon_d8_world_record :
    HasCycleStrongPowIndep 69 8 1947604370562 ∧
    (293 * 69 ^ 2) ^ 2 < 1947604370562 ∧
    34370637906392 ^ 8 ≤ 1947604370562 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_tree (n := 69) (M := 85922) (c1 := 17) (c2 := 293) (c3 := 4981) (lim := 4980) (depth := 13)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel),
   by decide +kernel, by decide +kernel⟩

theorem c73_shannon_d8_world_record :
    HasCycleStrongPowIndep 73 8 3059853671268 ∧
    (328 * 73 ^ 2) ^ 2 < 3059853671268 ∧
    36367427545004 ^ 8 ≤ 3059853671268 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_tree (n := 73) (M := 107748) (c1 := 18) (c2 := 328) (c3 := 5909) (lim := 5903) (depth := 13)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel),
   by decide +kernel, by decide +kernel⟩

theorem c77_shannon_d8_world_record :
    HasCycleStrongPowIndep 77 8 4692860667418 ∧
    (365 * 77 ^ 2) ^ 2 < 4692860667418 ∧
    38364514579427 ^ 8 ≤ 4692860667418 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_tree (n := 77) (M := 133498) (c1 := 19) (c2 := 365) (c3 := 6945) (lim := 6934) (depth := 13)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel),
   by decide +kernel, by decide +kernel⟩

end UncondCrowns.ExactExtremals
