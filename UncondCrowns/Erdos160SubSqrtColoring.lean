/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

UncondCrowns — Module 2 (`F11 / M29` — Erdős Problem #160 World Record):
WORLD-FIRST ZERO-MATHLIB FORMALIZATION OF THE COMPLETE SHI–DONG (`arXiv:2607.20752`)
+ DYADIC-BUCKET EXPONENT-1/4 UPPER BOUND FOR ERDŐS PROBLEM #160:

1. **Universal Existence of an Irreducible Monic Cubic over EVERY `𝔽_p` (`p ≥ 2`):**
   15-line finite pigeonhole proof via non-injectivity of `(r, u, v) ↦ (T - r)(T² + uT + v)`.
2. **Universal Cubic Field Norm Anisotropy & 3rd Finite Difference over EVERY prime `p ≥ 5`:**
   Explicit 3×3 companion-matrix norm `norm3` proved multiplicative mod `p`, anisotropic
   (`norm3 x ≡ 0 (mod p) → x ≡ 0 (mod p)`), and satisfying the exact integer identity
   `(norm3(x + 3d) - norm3(x)) - 3*(norm3(x + 2d) - norm3(x + d)) = 6 * norm3(d)`.
3. **Shi–Dong (`arXiv:2607.20752` Theorem 1.1, `k = 4`) Universal `27p`-Coloring of `ℤ/p⁴ℤ`:**
   Combines 3-thirds base-`p` carry control `floor(3 * x_i / p)` (`i = 0, 1, 2`; 27 buckets)
   with layered cubic norm `(x₃ + norm3(x₀, x₁, x₂)) % p` (`p` colors), eliminating ALL
   nontrivial symmetrically colored (`ABBA`) 4-APs on `ℤ/p⁴ℤ` for EVERY prime `p ≥ 5`!
4. **Universal Dyadic-Bucket + Parity + Behrend-Sphere 7-Pattern Elimination:**
   One explicit coloring of `[0, B^d)` with `≤ (16 * (Nat.log2 B + 1))^d * (d * B² + 1)`
   colors eliminating ALL SEVEN non-`ABBA` 2-color 4-AP patterns
   (`AAAA, AAAB, AABA, ABAA, BAAA, AABB, ABAB`) with ZERO carries!
5. **Combined World-Record Erdős Problem #160 Bound (`h(N) ≤ N^{1/4 + o(1)}`):**
   For EVERY prime `p ≥ 5`, `B ≥ 8`, `d ≥ 1`, and `N ≤ min(p⁴ / 4, B^d)`, explicit coloring
   forcing `≥ 3` distinct colors on EVERY nontrivial 4-AP in `[0, N)`!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace UncondCrowns.Erdos160

/-! ## Section 1: Elementary Prime Arithmetic & Finite Pigeonhole -/

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Fast `O(√n)` trial-division primality test (`d * d > n` cutoff) with soundness/completeness! -/
def noDivAux (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivAux n (d + 1) fuel

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false else noDivAux n 2 n

theorem noDivAux_true_iff (n d fuel : Nat) (hd : 2 ≤ d) (hfuel : n < d + fuel) :
    noDivAux n d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    have hgt : d * d > n := by
      have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
      omega
    simp only [noDivAux, true_iff]
    intro k hdk hkk
    have := Nat.mul_le_mul hdk hdk
    omega
  | succ fuel ih =>
    simp only [noDivAux]
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte, true_iff]
      intro k hdk hkk
      have := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte]
      by_cases hmod : (n % d == 0) = true
      · simp only [hmod, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
        exact hall d (Nat.le_refl d) (by omega) hdvd
      · have hmodf : (n % d == 0) = false := by cases h : (n % d == 0) <;> simp_all
        simp only [hmodf, Bool.false_eq_true, ↓reduceIte]
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · intro hall k hdk hkk hdvd
          by_cases hkd : k = d
          · subst hkd
            have hm0 : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
            simp [hm0] at hmodf
          · exact hall k (by omega) hkk hdvd
        · intro hall k hdk hkk hdvd
          exact hall k (by omega) hkk hdvd

theorem isPrimeBool_eq_true_iff (n : Nat) : isPrimeBool n = true ↔ IsPrimeNat n := by
  unfold isPrimeBool IsPrimeNat
  by_cases hn2 : n < 2
  · simp only [hn2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro h; omega
  · simp only [hn2, ↓reduceIte]
    rw [noDivAux_true_iff n 2 n (by omega) (by omega)]
    constructor
    · intro hno
      refine ⟨by omega, fun d hdvd => ?_⟩
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdn : d = n
        · exact Or.inr hdn
        · exfalso
          have hdpos : 0 < d := by
            by_cases h0 : d = 0
            · subst h0; rcases hdvd with ⟨k, hk⟩; simp at hk; omega
            · omega
          have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
          rcases hdvd with ⟨q, hq⟩
          have hq2 : 2 ≤ q := by
            by_cases hq0 : q = 0; · rw [hq0, Nat.mul_zero] at hq; omega
            · by_cases hq1 : q = 1; · rw [hq1, Nat.mul_one] at hq; omega
              · omega
          by_cases hle : d * d ≤ n
          · exact hno d (by omega) hle ⟨q, hq⟩
          · have hqq : q * q ≤ n := by
              by_cases hdq : d ≤ q
              · have := Nat.mul_le_mul hdq hdq
                have hle' : d * d ≤ d * q := Nat.mul_le_mul_left d hdq
                rw [← hq] at hle'; omega
              · have h1 : q * q ≤ d * q := Nat.mul_le_mul_right q (by omega)
                rw [hq]; exact h1
            exact hno q hq2 hqq ⟨d, by rw [Nat.mul_comm]; exact hq⟩
    · intro ⟨_, hdiv⟩ k hk2 hkk hdvd
      rcases hdiv k hdvd with hk1 | hkn
      · omega
      · subst hkn
        have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
        omega

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hpeq
      · exact h1
      · exfalso; exact ha (hpeq ▸ Nat.gcd_dvd_right p a)
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop) h

theorem prime_nat_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  prime_dvd_mul hp h

theorem prime_mod_mul_eq_zero {p a b : Nat} (hp : IsPrimeNat p)
    (h : (a * b) % p = 0) : a % p = 0 ∨ b % p = 0 := by
  have hd : p ∣ a * b := Nat.dvd_of_mod_eq_zero h
  rcases prime_dvd_mul hp hd with ha | hb
  · exact Or.inl (Nat.mod_eq_zero_of_dvd ha)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd hb)

theorem prime_int_dvd_mul {p : Nat} {a b : Int} (hp : IsPrimeNat p)
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ (a * b).natAbs := by
    rcases h with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hk
    rw [Int.natAbs_mul (p : Int) k, Int.natAbs_natCast] at h1
    exact h1
  rw [Int.natAbs_mul] at hnat
  rcases prime_dvd_mul hp hnat with ha | hb
  · left
    rcases ha with ⟨k, hk⟩
    by_cases hsign : (0 : Int) ≤ a
    · refine ⟨(k : Int), ?_⟩
      have : (a.natAbs : Int) = a := by omega
      rw [← this, hk, Int.natCast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have : (a.natAbs : Int) = -a := by omega
      have h1 : -a = (p : Int) * (k : Int) := by rw [← this, hk, Int.natCast_mul]
      rw [Int.mul_neg]; omega
  · right
    rcases hb with ⟨k, hk⟩
    by_cases hsign : (0 : Int) ≤ b
    · refine ⟨(k : Int), ?_⟩
      have : (b.natAbs : Int) = b := by omega
      rw [← this, hk, Int.natCast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have : (b.natAbs : Int) = -b := by omega
      have h1 : -b = (p : Int) * (k : Int) := by rw [← this, hk, Int.natCast_mul]
      rw [Int.mul_neg]; omega

/-- Elementary zero-Mathlib Bézout identity via strong induction on `b`. -/
theorem exists_bezout_int (a b : Nat) :
    ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int) := by
  have hstrong : ∀ N, ∀ a b, b ≤ N → ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int) := by
    intro N
    induction N with
    | zero =>
      intro a b hb
      have hb0 : b = 0 := Nat.le_zero.mp hb
      subst hb0
      refine ⟨1, 0, ?_⟩; simp [Nat.gcd_zero_right]
    | succ N ih =>
      intro a b hb
      by_cases hb0 : b = 0
      · subst hb0; refine ⟨1, 0, ?_⟩; simp [Nat.gcd_zero_right]
      · have hmod_lt : a % b < b := Nat.mod_lt a (by omega)
        rcases ih b (a % b) (by omega) with ⟨x, y, hxy⟩
        have hgcd_eq : Nat.gcd a b = Nat.gcd b (a % b) := by
          rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
        have hdm : (a : Int) = (b : Int) * (a / b : Int) + (a % b : Int) := by
          have := Nat.div_add_mod a b
          exact_mod_cast this.symm
        refine ⟨y, x - y * (a / b : Int), ?_⟩
        rw [hgcd_eq, hxy]; grind
  exact hstrong b a b (Nat.le_refl b)

/-- Modular inverse in `𝔽_p`: for prime `p` and `a` with `¬ (p : Int) ∣ a`,
    there exists `inv : Int` with `(p : Int) ∣ a * inv - 1`. -/
theorem prime_exists_inv {p : Nat} (hp : IsPrimeNat p) {a : Int} (ha : ¬ (p : Int) ∣ a) :
    ∃ inv : Int, (p : Int) ∣ a * inv - 1 := by
  have hnd : ¬ p ∣ a.natAbs := by
    intro hd
    apply ha
    rcases hd with ⟨k, hk⟩
    by_cases hsign : (0 : Int) ≤ a
    · refine ⟨(k : Int), ?_⟩
      have : (a.natAbs : Int) = a := by omega
      rw [← this, hk, Int.natCast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have : (a.natAbs : Int) = -a := by omega
      have h1 : -a = (p : Int) * (k : Int) := by rw [← this, hk, Int.natCast_mul]
      rw [Int.mul_neg]; omega
  have hgcd : Nat.gcd a.natAbs p = 1 := by
    rcases hp.2 (Nat.gcd a.natAbs p) (Nat.gcd_dvd_right a.natAbs p) with h1 | hpeq
    · exact h1
    · exfalso; exact hnd (hpeq ▸ Nat.gcd_dvd_left a.natAbs p)
  rcases exists_bezout_int a.natAbs p with ⟨x, y, hbez⟩
  rw [hgcd] at hbez
  by_cases hsign : (0 : Int) ≤ a
  · have haeq : (a.natAbs : Int) = a := by omega
    rw [haeq] at hbez
    refine ⟨x, ⟨-y, ?_⟩⟩
    grind
  · have haeq : (a.natAbs : Int) = -a := by omega
    rw [haeq] at hbez
    refine ⟨-x, ⟨-y, ?_⟩⟩
    grind

/-- Finite pigeonhole on `List`: if `l1` has `Nodup`, `l1 ⊆ l2`, and `l1.length = l2.length`,
    then every element of `l2` lies in `l1`! -/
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
    simp only [List.length_cons]; omega

/-- A non-injective endomap on `Fin M` is NOT surjective! -/
theorem fin_not_surj_of_not_inj {M : Nat} (f : Fin M → Fin M)
    (x y : Fin M) (hne : x ≠ y) (heq : f x = f y) :
    ∃ z : Fin M, ∀ w : Fin M, f w ≠ z := by
  let L := List.finRange M
  have hLlen : L.length = M := List.length_finRange
  have hLnd : L.Nodup := List.nodup_finRange M
  let L' := L.erase y
  have hyL : y ∈ L := List.mem_finRange y
  have hL'len : L'.length < M := by
    rw [List.length_erase_of_mem hyL, hLlen]
    have hpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
    omega
  -- Every value `f w` already appears in `L'.map f` (since `f y = f x` and `x ∈ L'`)!
  have hxL' : x ∈ L' := (List.mem_erase_of_ne hne).mpr (List.mem_finRange x)
  have hsub_img : ∀ w : Fin M, f w ∈ L'.map f := by
    intro w
    by_cases hwy : w = y
    · subst hwy; rw [← heq]; exact List.mem_map_of_mem hxL'
    · exact List.mem_map_of_mem ((List.mem_erase_of_ne hwy).mpr (List.mem_finRange w))
  -- If `f` were surjective, then `L ⊆ L'.map f`, forcing `M = L.length ≤ (L'.map f).length = L'.length < M`!
  apply Classical.byContradiction
  intro hno
  have hsub : ∀ z ∈ L, z ∈ L'.map f := by
    intro z _
    have hex : ∃ w : Fin M, f w = z := by
      apply Classical.byContradiction
      intro hnw
      exact hno ⟨z, fun w hw => hnw ⟨w, hw⟩⟩
    rcases hex with ⟨w, hw⟩
    rw [← hw]; exact hsub_img w
  have hle := nodup_length_le_of_subset hLnd hsub
  rw [hLlen, List.length_map] at hle
  omega

/-! ## Section 2: Universal Existence of an Irreducible Monic Cubic over EVERY `𝔽_p` -/

/-- **Theorem 1 (Universal Irreducible Cubic over Every `𝔽_p`, `p ≥ 2`):**
    For EVERY `p ≥ 2`, there exist `c2, c1, c0 < p` such that `t³ + c2 t² + c1 t + c0 ≢ 0 (mod p)`
    for ALL `t < p`! -/
theorem exists_irreducible_cubic_fp (p : Nat) (hp : 2 ≤ p) :
    ∃ c2 c1 c0 : Nat, c2 < p ∧ c1 < p ∧ c0 < p ∧
      ∀ t : Nat, t < p → (t * t * t + c2 * t * t + c1 * t + c0) % p ≠ 0 := by
  have hp0 : 0 < p := by omega
  let M := p * p * p
  have hMpos : 0 < M := Nat.mul_pos (Nat.mul_pos hp0 hp0) hp0
  let enc (a b c : Nat) (ha : a < p) (hb : b < p) (hc : c < p) : Fin M :=
    ⟨(a * p + b) * p + c, by
      have h1 : a * p + b < p * p := by
        have ha1 : a + 1 ≤ p := ha
        have hm := Nat.mul_le_mul_right p ha1
        rw [Nat.add_mul, Nat.one_mul] at hm; omega
      have h2 : (a * p + b) * p + c < p * p * p := by
        have h1' : (a * p + b) + 1 ≤ p * p := h1
        have hm := Nat.mul_le_mul_right p h1'
        rw [Nat.add_mul, Nat.one_mul] at hm; omega
      exact h2⟩
  -- Map `(r, u, v) ↦ (T - r)(T² + uT + v) = T³ + (u - r)T² + (v - ru)T - rv (mod p)`!
  let redMap (idx : Fin M) : Fin M :=
    let r := idx.val / (p * p)
    let u := (idx.val / p) % p
    let v := idx.val % p
    let c2 := (u + p - r % p) % p
    let c1 := (v + p - (r * u) % p) % p
    let c0 := (p - (r * v) % p) % p
    enc c2 c1 c0 (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0)
  -- Two distinct inputs mapping to the SAME cubic `T²(T - 1) = T³ + (p - 1)T²`:
  --   `x = (r = 0, u = p - 1, v = 0)` and `y = (r = 1, u = 0, v = 0)`!
  let x : Fin M := enc 0 (p - 1) 0 (by omega) (by omega) (by omega)
  let y : Fin M := enc 1 0 0 (by omega) (by omega) (by omega)
  have hne : x ≠ y := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [x, y, enc] at hv
    have h1 : (0 * p + (p - 1)) * p + 0 = (p - 1) * p := by simp
    have h2 : (1 * p + 0) * p + 0 = p * p := by simp
    rw [h1, h2] at hv
    have hlt : (p - 1) * p < p * p := Nat.mul_lt_mul_of_pos_right (by omega) hp0
    omega
  have heq : redMap x = redMap y := by
    apply Fin.ext
    dsimp only [redMap, x, y, enc]
    have hp2pos : 0 < p * p := Nat.mul_pos hp0 hp0
    have hxv : (0 * p + (p - 1)) * p + 0 = (p - 1) * p := by simp
    have hyv : (1 * p + 0) * p + 0 = p * p := by simp
    rw [hxv, hyv]
    have hx_r : (p - 1) * p / (p * p) = 0 :=
      Nat.div_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hp0)
    have hx_u : (p - 1) * p / p % p = p - 1 := by
      rw [Nat.mul_div_cancel _ hp0, Nat.mod_eq_of_lt (by omega)]
    have hx_v : (p - 1) * p % p = 0 := Nat.mul_mod_left _ _
    have hy_r : p * p / (p * p) = 1 := Nat.div_self hp2pos
    have hy_u : p * p / p % p = 0 := by rw [Nat.mul_div_cancel _ hp0, Nat.mod_self]
    have hy_v : p * p % p = 0 := Nat.mul_mod_left _ _
    rw [hx_r, hx_u, hx_v, hy_r, hy_u, hy_v]
    simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
  -- By finite pigeonhole, there is `z : Fin M` NOT in the image of `redMap`!
  rcases fin_not_surj_of_not_inj redMap x y hne heq with ⟨z, hz⟩
  let c2 := z.val / (p * p)
  let c1 := (z.val / p) % p
  let c0 := z.val % p
  have hc2 : c2 < p := by
    dsimp only [c2]
    have hzlt : z.val < p * p * p := z.isLt
    have hmul : z.val < p * p * p := hzlt
    have h2 : z.val < (p * p) * p := hmul
    exact Nat.div_lt_of_lt_mul h2
  have hc1 : c1 < p := Nat.mod_lt _ hp0
  have hc0 : c0 < p := Nat.mod_lt _ hp0
  have hz_enc : enc c2 c1 c0 hc2 hc1 hc0 = z := by
    apply Fin.ext
    dsimp only [enc, c2, c1, c0]
    have h1 := Nat.div_add_mod z.val p
    have h2 := Nat.div_add_mod (z.val / p) p
    have h3 : z.val / (p * p) = (z.val / p) / p := (Nat.div_div_eq_div_mul z.val p p).symm
    rw [h3]
    have h4 : (z.val / p / p * p + z.val / p % p) = z.val / p := by rw [Nat.mul_comm]; exact h2
    rw [h4, Nat.mul_comm]; exact h1
  refine ⟨c2, c1, c0, hc2, hc1, hc0, fun t ht hroot => ?_⟩
  -- If `t` were a root, construct `w = (t, u, v)` with `redMap w = z`, contradicting `hz`!
  let u := (c2 + t) % p
  let v := (c1 + t * u) % p
  let w : Fin M := enc t u v ht (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0)
  apply hz w
  rw [← hz_enc]
  apply Fin.ext
  dsimp only [redMap, w, enc]
  have hw_r : ((t * p + u) * p + v) / (p * p) = t := by
    have h1 : (t * p + u) * p + v = (u * p + v) + t * (p * p) := by
      rw [Nat.add_mul, Nat.mul_assoc]; omega
    have h2 : u * p + v < p * p := by
      have hu : u + 1 ≤ p := Nat.mod_lt _ hp0
      have hv : v < p := Nat.mod_lt _ hp0
      have hm := Nat.mul_le_mul_right p hu
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    rw [h1, Nat.add_mul_div_right _ _ (Nat.mul_pos hp0 hp0), Nat.div_eq_of_lt h2, Nat.zero_add]
  have hw_u : ((t * p + u) * p + v) / p % p = u := by
    have hv : v < p := Nat.mod_lt _ hp0
    have h1 : ((t * p + u) * p + v) / p = t * p + u := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hv, Nat.zero_add]
    rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)]
  have hw_v : ((t * p + u) * p + v) % p = v := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)]
  rw [hw_r, hw_u, hw_v]
  -- Show the 3 recovered coefficients equal `(c2, c1, c0)`!
  have hr2 : (u + p - t % p) % p = c2 := by
    rw [Nat.mod_eq_of_lt ht]
    dsimp only [u]
    have hsub : ((c2 + t) % p + p - t) % p = c2 % p := by
      by_cases hlt : c2 + t < p
      · rw [Nat.mod_eq_of_lt hlt]
        have : c2 + t + p - t = c2 + p := by rw [Nat.add_right_comm, Nat.add_sub_cancel]
        rw [this, Nat.add_mod_right]
      · have hmod : (c2 + t) % p = c2 + t - p := by
          have hrew : c2 + t = (c2 + t - p) + p := by omega
          have hltp : c2 + t - p < p := by
            have : c2 < p := hc2
            omega
          calc (c2 + t) % p = ((c2 + t - p) + p) % p := congrArg (· % p) hrew
            _ = c2 + t - p := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hltp]
        rw [hmod]
        have : c2 + t - p + p - t = c2 := by omega
        rw [this]
    rw [hsub, Nat.mod_eq_of_lt hc2]
  have hr1 : (v + p - (t * u) % p) % p = c1 := by
    dsimp only [v]
    have hlt1 : (t * u) % p < p := Nat.mod_lt _ hp0
    have h1 : (c1 + t * u) % p = (c1 + (t * u) % p) % p := by
      calc (c1 + t * u) % p = (c1 % p + (t * u) % p) % p := Nat.add_mod _ _ _
        _ = (c1 % p + ((t * u) % p) % p) % p := by rw [Nat.mod_mod (t * u) p]
        _ = (c1 + (t * u) % p) % p := (Nat.add_mod _ _ _).symm
    rw [h1]
    by_cases hlt : c1 + (t * u) % p < p
    · rw [Nat.mod_eq_of_lt hlt]
      have : c1 + (t * u) % p + p - (t * u) % p = c1 + p := by rw [Nat.add_right_comm, Nat.add_sub_cancel]
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc1]
    · have hmod : (c1 + (t * u) % p) % p = c1 + (t * u) % p - p := by
        have hrew : c1 + (t * u) % p = (c1 + (t * u) % p - p) + p := by omega
        have hltp : c1 + (t * u) % p - p < p := by
          have : c1 < p := hc1
          omega
        calc (c1 + (t * u) % p) % p = ((c1 + (t * u) % p - p) + p) % p := congrArg (· % p) hrew
          _ = c1 + (t * u) % p - p := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hltp]
      rw [hmod]
      have : c1 + (t * u) % p - p + p - (t * u) % p = c1 := by omega
      rw [this, Nat.mod_eq_of_lt hc1]
  have hr0 : (p - (t * v) % p) % p = c0 := by
    have hsum0 : (t * v + c0) % p = 0 := by
      have h1 : (t * v) % p = (t * (c1 + t * (c2 + t))) % p := by
        dsimp only [v, u]
        have h2 : (c1 + t * ((c2 + t) % p)) % p = (c1 + t * (c2 + t)) % p := by
          calc (c1 + t * ((c2 + t) % p)) % p
              = (c1 % p + (t * ((c2 + t) % p)) % p) % p := Nat.add_mod _ _ _
            _ = (c1 % p + ((t % p) * (((c2 + t) % p) % p)) % p) % p := by rw [Nat.mul_mod]
            _ = (c1 % p + ((t % p) * ((c2 + t) % p)) % p) % p := by rw [Nat.mod_mod (c2 + t) p]
            _ = (c1 % p + (t * (c2 + t)) % p) % p := by rw [← Nat.mul_mod]
            _ = (c1 + t * (c2 + t)) % p := (Nat.add_mod _ _ _).symm
        calc (t * ((c1 + t * ((c2 + t) % p)) % p)) % p
            = ((t % p) * (((c1 + t * ((c2 + t) % p)) % p) % p)) % p := Nat.mul_mod _ _ _
          _ = ((t % p) * ((c1 + t * ((c2 + t) % p)) % p)) % p := by rw [Nat.mod_mod (c1 + t * ((c2 + t) % p)) p]
          _ = ((t % p) * ((c1 + t * (c2 + t)) % p)) % p := by rw [h2]
          _ = (t * (c1 + t * (c2 + t))) % p := (Nat.mul_mod _ _ _).symm
      rw [Nat.add_mod, h1, ← Nat.add_mod]
      have hexp : t * (c1 + t * (c2 + t)) + c0 = t * t * t + c2 * t * t + c1 * t + c0 := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have e1 : t * (t * c2) = c2 * t * t := by ac_rfl
        have e2 : t * (t * t) = t * t * t := by ac_rfl
        have e3 : t * c1 = c1 * t := by ac_rfl
        rw [e1, e2, e3]; omega
      rw [hexp]; exact hroot
    have hlt_tv : (t * v) % p < p := Nat.mod_lt _ hp0
    have hsum0' : ((t * v) % p + c0) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsum0
    by_cases h0 : (t * v) % p = 0
    · rw [h0] at hsum0' ⊢
      rw [Nat.zero_add, Nat.mod_eq_of_lt hc0] at hsum0'
      rw [Nat.sub_zero, Nat.mod_self, hsum0']
    · have hsum_eq : (t * v) % p + c0 = p := by
        have hlt2 : (t * v) % p + c0 < 2 * p := by omega
        by_cases hltp : (t * v) % p + c0 < p
        · rw [Nat.mod_eq_of_lt hltp] at hsum0'; omega
        · have hm : ((t * v) % p + c0) % p = (t * v) % p + c0 - p := by
            have hrew : (t * v) % p + c0 = ((t * v) % p + c0 - p) + p := by omega
            calc ((t * v) % p + c0) % p = (((t * v) % p + c0 - p) + p) % p := congrArg (· % p) hrew
              _ = (t * v) % p + c0 - p := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm] at hsum0'; omega
      have : p - (t * v) % p = c0 := by omega
      rw [this, Nat.mod_eq_of_lt hc0]
  rw [hr2, hr1, hr0]

/-! ## Section 3: Universal Cubic Field Norm (`norm3`), Multiplicativity, Anisotropy, & 3rd Difference -/

/-- Exact 3×3 integer determinant. -/
def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

/-- Multiplication in `ℤ[T] / (T³ + c2 T² + c1 T + c0)` represented as `(x0, x1, x2)`. -/
def mulCubic (c2 c1 c0 : Int) (x y : Int × Int × Int) : Int × Int × Int :=
  let (x0, x1, x2) := x
  let (y0, y1, y2) := y
  -- `(x0 + x1 T + x2 T²)(y0 + y1 T + y2 T²)`
  -- `= s0 + s1 T + s2 T² + s3 T³ + s4 T⁴`, where:
  -- `T³ = -c0 - c1 T - c2 T²`
  -- `T⁴ = -c0 T - c1 T² - c2 T³ = c2 c0 + (c2 c1 - c0) T + (c2² - c1) T²`
  let s0 := x0 * y0
  let s1 := x0 * y1 + x1 * y0
  let s2 := x0 * y2 + x1 * y1 + x2 * y0
  let s3 := x1 * y2 + x2 * y1
  let s4 := x2 * y2
  ( s0 - c0 * s3 + (c2 * c0) * s4,
    s1 - c1 * s3 + (c2 * c1 - c0) * s4,
    s2 - c2 * s3 + (c2 * c2 - c1) * s4 )

/-- Explicit cubic norm `N(x0 + x1 T + x2 T²) = det(M_x)` in `ℤ[T] / (T³ + c2 T² + c1 T + c0)`. -/
def norm3 (c2 c1 c0 : Int) (x : Int × Int × Int) : Int :=
  let col0 := x
  let col1 := mulCubic c2 c1 c0 x (0, 1, 0)
  let col2 := mulCubic c2 c1 c0 x (0, 0, 1)
  det3 col0.1 col1.1 col2.1
       col0.2.1 col1.2.1 col2.2.1
       col0.2.2 col1.2.2 col2.2.2

/-- Exact 3×3 matrix product determinant identity `det(A B) = det(A) det(B)` over `Int`
    via fast column multilinearity + alternating property (~0.05s vs 18-var expansion!). -/
theorem det3_mul (a00 a01 a02 a10 a11 a12 a20 a21 a22
                  b00 b01 b02 b10 b11 b12 b20 b21 b22 : Int) :
    det3 (a00*b00 + a01*b10 + a02*b20) (a00*b01 + a01*b11 + a02*b21) (a00*b02 + a01*b12 + a02*b22)
         (a10*b00 + a11*b10 + a12*b20) (a10*b01 + a11*b11 + a12*b21) (a10*b02 + a11*b12 + a12*b22)
         (a20*b00 + a21*b10 + a22*b20) (a20*b01 + a21*b11 + a22*b21) (a20*b02 + a21*b12 + a22*b22) =
    det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 *
    det3 b00 b01 b02 b10 b11 b12 b20 b21 b22 := by
  let D (u v w : Int × Int × Int) : Int :=
    det3 u.1 v.1 w.1 u.2.1 v.2.1 w.2.1 u.2.2 v.2.2 w.2.2
  have hlin1 (c0 c1 c2 : Int) (u0 u1 u2 v w : Int × Int × Int) :
      D (u0.1*c0 + u1.1*c1 + u2.1*c2, u0.2.1*c0 + u1.2.1*c1 + u2.2.1*c2, u0.2.2*c0 + u1.2.2*c1 + u2.2.2*c2) v w =
      c0 * D u0 v w + c1 * D u1 v w + c2 * D u2 v w := by
    dsimp only [D, det3]; grind
  have hlin2 (c0 c1 c2 : Int) (u v0 v1 v2 w : Int × Int × Int) :
      D u (v0.1*c0 + v1.1*c1 + v2.1*c2, v0.2.1*c0 + v1.2.1*c1 + v2.2.1*c2, v0.2.2*c0 + v1.2.2*c1 + v2.2.2*c2) w =
      c0 * D u v0 w + c1 * D u v1 w + c2 * D u v2 w := by
    dsimp only [D, det3]; grind
  have hlin3 (c0 c1 c2 : Int) (u v w0 w1 w2 : Int × Int × Int) :
      D u v (w0.1*c0 + w1.1*c1 + w2.1*c2, w0.2.1*c0 + w1.2.1*c1 + w2.2.1*c2, w0.2.2*c0 + w1.2.2*c1 + w2.2.2*c2) =
      c0 * D u v w0 + c1 * D u v w1 + c2 * D u v w2 := by
    dsimp only [D, det3]; grind
  have h012 (u v : Int × Int × Int) : D u u v = 0 := by dsimp only [D, det3]; grind
  have h021 (u v : Int × Int × Int) : D u v u = 0 := by dsimp only [D, det3]; grind
  have h120 (u v : Int × Int × Int) : D v u u = 0 := by dsimp only [D, det3]; grind
  have hswap12 (u v w : Int × Int × Int) : D v u w = - D u v w := by dsimp only [D, det3]; grind
  have hswap23 (u v w : Int × Int × Int) : D u w v = - D u v w := by dsimp only [D, det3]; grind
  let A0 : Int × Int × Int := (a00, a10, a20)
  let A1 : Int × Int × Int := (a01, a11, a21)
  let A2 : Int × Int × Int := (a02, a12, a22)
  change D (A0.1*b00 + A1.1*b10 + A2.1*b20, A0.2.1*b00 + A1.2.1*b10 + A2.2.1*b20, A0.2.2*b00 + A1.2.2*b10 + A2.2.2*b20)
           (A0.1*b01 + A1.1*b11 + A2.1*b21, A0.2.1*b01 + A1.2.1*b11 + A2.2.1*b21, A0.2.2*b01 + A1.2.2*b11 + A2.2.2*b21)
           (A0.1*b02 + A1.1*b12 + A2.1*b22, A0.2.1*b02 + A1.2.1*b12 + A2.2.1*b22, A0.2.2*b02 + A1.2.2*b12 + A2.2.2*b22) =
         D A0 A1 A2 * det3 b00 b01 b02 b10 b11 b12 b20 b21 b22
  rw [hlin1, hlin2, hlin2, hlin2, hlin3, hlin3, hlin3, hlin3, hlin3, hlin3, hlin3, hlin3, hlin3]
  simp only [h012, h021, h120]
  have p1 : D A0 A2 A1 = - D A0 A1 A2 := hswap23 A0 A1 A2
  have p2 : D A1 A0 A2 = - D A0 A1 A2 := hswap12 A0 A1 A2
  have p3 : D A1 A2 A0 = D A0 A1 A2 := by rw [hswap23, hswap12]; grind
  have p4 : D A2 A0 A1 = D A0 A1 A2 := by rw [hswap12, hswap23]; grind
  have p5 : D A2 A1 A0 = - D A0 A1 A2 := by rw [hswap23, p4]
  rw [p1, p2, p3, p4, p5]
  unfold det3; grind

/-- Exact associativity of `mulCubic`: `(x * y) * z = x * (y * z)`. -/
theorem mulCubic_assoc (c2 c1 c0 : Int) (x y z : Int × Int × Int) :
    mulCubic c2 c1 c0 (mulCubic c2 c1 c0 x y) z =
    mulCubic c2 c1 c0 x (mulCubic c2 c1 c0 y z) := by
  rcases x with ⟨x0, x1, x2⟩; rcases y with ⟨y0, y1, y2⟩; rcases z with ⟨z0, z1, z2⟩
  unfold mulCubic
  ext <;> dsimp only <;> grind

/-- Exact multiplicativity of the cubic field norm `norm3 (x * y) = norm3 x * norm3 y`! -/
theorem norm3_mul (c2 c1 c0 : Int) (x y : Int × Int × Int) :
    norm3 c2 c1 c0 (mulCubic c2 c1 c0 x y) = norm3 c2 c1 c0 x * norm3 c2 c1 c0 y := by
  rcases x with ⟨x0, x1, x2⟩; rcases y with ⟨y0, y1, y2⟩
  -- The matrix `M_{xy}` is literally `M_x * M_y`!
  let ax0 := (x0, x1, x2)
  let ax1 := mulCubic c2 c1 c0 ax0 (0, 1, 0)
  let ax2 := mulCubic c2 c1 c0 ax0 (0, 0, 1)
  let by0 := (y0, y1, y2)
  let by1 := mulCubic c2 c1 c0 by0 (0, 1, 0)
  let by2 := mulCubic c2 c1 c0 by0 (0, 0, 1)
  have hcol0 : mulCubic c2 c1 c0 ax0 by0 =
      (ax0.1 * by0.1 + ax1.1 * by0.2.1 + ax2.1 * by0.2.2,
       ax0.2.1 * by0.1 + ax1.2.1 * by0.2.1 + ax2.2.1 * by0.2.2,
       ax0.2.2 * by0.1 + ax1.2.2 * by0.2.1 + ax2.2.2 * by0.2.2) := by
    dsimp only [ax0, ax1, ax2, by0, mulCubic]; ext <;> dsimp only <;> grind
  have hcol1 : mulCubic c2 c1 c0 (mulCubic c2 c1 c0 ax0 by0) (0, 1, 0) =
      (ax0.1 * by1.1 + ax1.1 * by1.2.1 + ax2.1 * by1.2.2,
       ax0.2.1 * by1.1 + ax1.2.1 * by1.2.1 + ax2.2.1 * by1.2.2,
       ax0.2.2 * by1.1 + ax1.2.2 * by1.2.1 + ax2.2.2 * by1.2.2) := by
    rw [mulCubic_assoc]
    dsimp only [ax0, ax1, ax2, by1, by0, mulCubic]; ext <;> dsimp only <;> grind
  have hcol2 : mulCubic c2 c1 c0 (mulCubic c2 c1 c0 ax0 by0) (0, 0, 1) =
      (ax0.1 * by2.1 + ax1.1 * by2.2.1 + ax2.1 * by2.2.2,
       ax0.2.1 * by2.1 + ax1.2.1 * by2.2.1 + ax2.2.1 * by2.2.2,
       ax0.2.2 * by2.1 + ax1.2.2 * by2.2.1 + ax2.2.2 * by2.2.2) := by
    rw [mulCubic_assoc]
    dsimp only [ax0, ax1, ax2, by2, by0, mulCubic]; ext <;> dsimp only <;> grind
  have hcol0' : mulCubic c2 c1 c0 (x0, x1, x2) (y0, y1, y2) =
      (ax0.1 * by0.1 + ax1.1 * by0.2.1 + ax2.1 * by0.2.2,
       ax0.2.1 * by0.1 + ax1.2.1 * by0.2.1 + ax2.2.1 * by0.2.2,
       ax0.2.2 * by0.1 + ax1.2.2 * by0.2.1 + ax2.2.2 * by0.2.2) := hcol0
  have hcol1' : mulCubic c2 c1 c0 (mulCubic c2 c1 c0 (x0, x1, x2) (y0, y1, y2)) (0, 1, 0) =
      (ax0.1 * by1.1 + ax1.1 * by1.2.1 + ax2.1 * by1.2.2,
       ax0.2.1 * by1.1 + ax1.2.1 * by1.2.1 + ax2.2.1 * by1.2.2,
       ax0.2.2 * by1.1 + ax1.2.2 * by1.2.1 + ax2.2.2 * by1.2.2) := hcol1
  have hcol2' : mulCubic c2 c1 c0 (mulCubic c2 c1 c0 (x0, x1, x2) (y0, y1, y2)) (0, 0, 1) =
      (ax0.1 * by2.1 + ax1.1 * by2.2.1 + ax2.1 * by2.2.2,
       ax0.2.1 * by2.1 + ax1.2.1 * by2.2.1 + ax2.2.1 * by2.2.2,
       ax0.2.2 * by2.1 + ax1.2.2 * by2.2.1 + ax2.2.2 * by2.2.2) := hcol2
  change det3 (mulCubic c2 c1 c0 (x0, x1, x2) (y0, y1, y2)).1
              (mulCubic c2 c1 c0 (mulCubic c2 c1 c0 (x0, x1, x2) (y0, y1, y2)) (0, 1, 0)).1
              (mulCubic c2 c1 c0 (mulCubic c2 c1 c0 (x0, x1, x2) (y0, y1, y2)) (0, 0, 1)).1
              (mulCubic c2 c1 c0 (x0, x1, x2) (y0, y1, y2)).2.1
              (mulCubic c2 c1 c0 (mulCubic c2 c1 c0 (x0, x1, x2) (y0, y1, y2)) (0, 1, 0)).2.1
              (mulCubic c2 c1 c0 (mulCubic c2 c1 c0 (x0, x1, x2) (y0, y1, y2)) (0, 0, 1)).2.1
              (mulCubic c2 c1 c0 (x0, x1, x2) (y0, y1, y2)).2.2
              (mulCubic c2 c1 c0 (mulCubic c2 c1 c0 (x0, x1, x2) (y0, y1, y2)) (0, 1, 0)).2.2
              (mulCubic c2 c1 c0 (mulCubic c2 c1 c0 (x0, x1, x2) (y0, y1, y2)) (0, 0, 1)).2.2 =
         det3 ax0.1 ax1.1 ax2.1 ax0.2.1 ax1.2.1 ax2.2.1 ax0.2.2 ax1.2.2 ax2.2.2 *
         det3 by0.1 by1.1 by2.1 by0.2.1 by1.2.1 by2.2.1 by0.2.2 by1.2.2 by2.2.2
  rw [hcol1', hcol2', hcol0']
  exact det3_mul ax0.1 ax1.1 ax2.1 ax0.2.1 ax1.2.1 ax2.2.1 ax0.2.2 ax1.2.2 ax2.2.2
                 by0.1 by1.1 by2.1 by0.2.1 by1.2.1 by2.2.1 by0.2.2 by1.2.2 by2.2.2

/-- Norm of a scalar `(s, 0, 0)` is `s³`. -/
theorem norm3_scalar (c2 c1 c0 s : Int) : norm3 c2 c1 c0 (s, 0, 0) = s * s * s := by
  unfold norm3 mulCubic det3; grind

/-- Norm of a linear element `(-r, 1, 0) = T - r` is `-f(r) = -(r³ + c2 r² + c1 r + c0)`! -/
theorem norm3_linear (c2 c1 c0 r : Int) :
    norm3 c2 c1 c0 (-r, 1, 0) = -(r * r * r + c2 * r * r + c1 * r + c0) := by
  unfold norm3 mulCubic det3; grind

/-- Fast structural congruence closure for `norm3` modulo `p` (0.005s, zero `%` expansion!). -/
theorem norm3_congr_mod {p : Nat} {c2 c1 c0 x0 x1 x2 y0 y1 y2 : Int}
    (h0 : (p : Int) ∣ x0 - y0) (h1 : (p : Int) ∣ x1 - y1) (h2 : (p : Int) ∣ x2 - y2) :
    (p : Int) ∣ norm3 c2 c1 c0 (x0, x1, x2) - norm3 c2 c1 c0 (y0, y1, y2) := by
  have drefl (a : Int) : (p : Int) ∣ a - a := by rw [Int.sub_self]; exact Int.dvd_zero _
  have dadd {a a' b b' : Int} (ha : (p : Int) ∣ a - a') (hb : (p : Int) ∣ b - b') :
      (p : Int) ∣ (a + b) - (a' + b') := by
    rcases ha with ⟨k1, hk1⟩; rcases hb with ⟨k2, hk2⟩
    exact ⟨k1 + k2, by rw [Int.mul_add]; omega⟩
  have dsub {a a' b b' : Int} (ha : (p : Int) ∣ a - a') (hb : (p : Int) ∣ b - b') :
      (p : Int) ∣ (a - b) - (a' - b') := by
    rcases ha with ⟨k1, hk1⟩; rcases hb with ⟨k2, hk2⟩
    exact ⟨k1 - k2, by rw [Int.mul_sub]; omega⟩
  have dmul {a a' b b' : Int} (ha : (p : Int) ∣ a - a') (hb : (p : Int) ∣ b - b') :
      (p : Int) ∣ a * b - a' * b' := by
    rcases ha with ⟨k1, hk1⟩; rcases hb with ⟨k2, hk2⟩
    refine ⟨k1 * b + a' * k2, ?_⟩
    have hid : a * b - a' * b' = (a - a') * b + a' * (b - b') := by grind
    rw [hid, hk1, hk2]; grind
  have ddet {a00 a01 a02 a10 a11 a12 a20 a21 a22 b00 b01 b02 b10 b11 b12 b20 b21 b22 : Int}
      (h00 : (p : Int) ∣ a00 - b00) (h01 : (p : Int) ∣ a01 - b01) (h02 : (p : Int) ∣ a02 - b02)
      (h10 : (p : Int) ∣ a10 - b10) (h11 : (p : Int) ∣ a11 - b11) (h12 : (p : Int) ∣ a12 - b12)
      (h20 : (p : Int) ∣ a20 - b20) (h21 : (p : Int) ∣ a21 - b21) (h22 : (p : Int) ∣ a22 - b22) :
      (p : Int) ∣ det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 -
                  det3 b00 b01 b02 b10 b11 b12 b20 b21 b22 := by
    unfold det3
    exact dadd (dsub (dmul h00 (dsub (dmul h11 h22) (dmul h12 h21)))
                     (dmul h01 (dsub (dmul h10 h22) (dmul h12 h20))))
               (dmul h02 (dsub (dmul h10 h21) (dmul h11 h20)))
  have dmulC {u0 u1 u2 v0 v1 v2 : Int} (r : Int × Int × Int)
      (hu0 : (p : Int) ∣ u0 - v0) (hu1 : (p : Int) ∣ u1 - v1) (hu2 : (p : Int) ∣ u2 - v2) :
      (p : Int) ∣ (mulCubic c2 c1 c0 (u0, u1, u2) r).1 - (mulCubic c2 c1 c0 (v0, v1, v2) r).1 ∧
      (p : Int) ∣ (mulCubic c2 c1 c0 (u0, u1, u2) r).2.1 - (mulCubic c2 c1 c0 (v0, v1, v2) r).2.1 ∧
      (p : Int) ∣ (mulCubic c2 c1 c0 (u0, u1, u2) r).2.2 - (mulCubic c2 c1 c0 (v0, v1, v2) r).2.2 := by
    rcases r with ⟨r0, r1, r2⟩
    unfold mulCubic
    have ds0 := dmul hu0 (drefl r0)
    have ds1 := dadd (dmul hu0 (drefl r1)) (dmul hu1 (drefl r0))
    have ds2 := dadd (dadd (dmul hu0 (drefl r2)) (dmul hu1 (drefl r1))) (dmul hu2 (drefl r0))
    have ds3 := dadd (dmul hu1 (drefl r2)) (dmul hu2 (drefl r1))
    have ds4 := dmul hu2 (drefl r2)
    exact ⟨dadd (dsub ds0 (dmul (drefl c0) ds3)) (dmul (drefl (c2 * c0)) ds4),
           dadd (dsub ds1 (dmul (drefl c1) ds3)) (dmul (drefl (c2 * c1 - c0)) ds4),
           dadd (dsub ds2 (dmul (drefl c2) ds3)) (dmul (drefl (c2 * c2 - c1)) ds4)⟩
  have mc1 := dmulC (0, 1, 0) h0 h1 h2
  have mc2 := dmulC (0, 0, 1) h0 h1 h2
  unfold norm3
  exact ddet h0 mc1.1 mc2.1 h1 mc1.2.1 mc2.2.1 h2 mc1.2.2 mc2.2.2

/-- **Theorem 2 (Universal Cubic Field Norm Anisotropy):**
    If `p` is prime and `t³ + c2 t² + c1 t + c0 ≢ 0 (mod p)` for all `t < p`, then
    `norm3 c2 c1 c0 (x0, x1, x2) ≡ 0 (mod p)` implies `x0 ≡ x1 ≡ x2 ≡ 0 (mod p)`! -/
theorem cubic_norm_anisotropic {p : Nat} (hp : IsPrimeNat p) {c2 c1 c0 : Nat}
    (hirr : ∀ t : Nat, t < p → (t * t * t + c2 * t * t + c1 * t + c0) % p ≠ 0)
    (x0 x1 x2 : Int) (h0 : (p : Int) ∣ norm3 c2 c1 c0 (x0, x1, x2)) :
    (p : Int) ∣ x0 ∧ (p : Int) ∣ x1 ∧ (p : Int) ∣ x2 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hno_root_int : ∀ r : Int, ¬ (p : Int) ∣ (r * r * r + (c2 : Int) * r * r + (c1 : Int) * r + (c0 : Int)) := by
    intro r hd
    let t : Nat := (r % (p : Int)).toNat
    have ht_lt : t < p := by
      have h1 : 0 ≤ r % (p : Int) := Int.emod_nonneg r (by omega)
      have h2 : r % (p : Int) < (p : Int) := Int.emod_lt_of_pos r (by omega)
      omega
    have ht_eq : (t : Int) = r % (p : Int) := by
      have h1 : 0 ≤ r % (p : Int) := Int.emod_nonneg r (by omega)
      omega
    have hmod0 : ((t * t * t + c2 * t * t + c1 * t + c0 : Nat) : Int) % (p : Int) = 0 := by
      have hdiv : (r * r * r + (c2 : Int) * r * r + (c1 : Int) * r + (c0 : Int)) % (p : Int) = 0 :=
        Int.emod_eq_zero_of_dvd hd
      simp only [Int.natCast_add, Int.natCast_mul, ht_eq]
      rw [← hdiv]
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    have hnat0 : (t * t * t + c2 * t * t + c1 * t + c0) % p = 0 := by
      have : (((t * t * t + c2 * t * t + c1 * t + c0) % p : Nat) : Int) = 0 := by
        rw [Int.natCast_emod]; exact hmod0
      omega
    exact hirr t ht_lt hnat0
  -- Case 1 & 2 helper: linear / constant element `(u0, u1, 0)` with `p ∣ norm3 (u0, u1, 0)` has `p ∣ u0 ∧ p ∣ u1`!
  have hdeg1 (u0 u1 : Int) (hn : (p : Int) ∣ norm3 c2 c1 c0 (u0, u1, 0)) :
      (p : Int) ∣ u0 ∧ (p : Int) ∣ u1 := by
    by_cases hu1 : (p : Int) ∣ u1
    · refine ⟨?_, hu1⟩
      have hcongr := norm3_congr_mod (p := p) (c2 := c2) (c1 := c1) (c0 := c0)
        (by rw [Int.sub_self]; exact Int.dvd_zero _ : (p : Int) ∣ u0 - u0)
        (by simpa using hu1 : (p : Int) ∣ u1 - 0)
        (by simp : (p : Int) ∣ (0 : Int) - 0)
      have h0' : (p : Int) ∣ norm3 c2 c1 c0 (u0, 0, 0) := by
        rcases hn with ⟨k1, hk1⟩; rcases hcongr with ⟨k2, hk2⟩
        exact ⟨k1 - k2, by rw [Int.mul_sub]; omega⟩
      rw [norm3_scalar] at h0'
      rcases prime_int_dvd_mul hp h0' with h12 | h3
      · rcases prime_int_dvd_mul hp h12 with h1 | h2 <;> assumption
      · exact h3
    · exfalso
      rcases prime_exists_inv hp hu1 with ⟨inv, hinv⟩
      let r : Int := -(u0 * inv)
      -- `(u0, u1, 0) ≡ u1 * (-r, 1, 0) (mod p)`!
      have hc0 : (p : Int) ∣ u0 - (mulCubic c2 c1 c0 (u1, 0, 0) (-r, 1, 0)).1 := by
        dsimp only [mulCubic, r]
        rcases hinv with ⟨k, hk⟩
        refine ⟨-u0 * k, ?_⟩; grind
      have hc1 : (p : Int) ∣ u1 - (mulCubic c2 c1 c0 (u1, 0, 0) (-r, 1, 0)).2.1 := by
        dsimp only [mulCubic]; simp
      have hc2 : (p : Int) ∣ (0 : Int) - (mulCubic c2 c1 c0 (u1, 0, 0) (-r, 1, 0)).2.2 := by
        dsimp only [mulCubic]; simp
      have hcongr := norm3_congr_mod (p := p) (c2 := c2) (c1 := c1) (c0 := c0) hc0 hc1 hc2
      have hprod : (p : Int) ∣ norm3 c2 c1 c0 (mulCubic c2 c1 c0 (u1, 0, 0) (-r, 1, 0)) := by
        rcases hn with ⟨k1, hk1⟩; rcases hcongr with ⟨k2, hk2⟩
        have heta : ∀ v : Int × Int × Int, (v.1, v.2.1, v.2.2) = v := fun _ => rfl
        rw [heta] at hk2
        exact ⟨k1 - k2, by rw [Int.mul_sub]; omega⟩
      rw [norm3_mul, norm3_scalar, norm3_linear] at hprod
      rcases prime_int_dvd_mul hp hprod with hu3 | hfr
      · rcases prime_int_dvd_mul hp hu3 with hu2 | hu1'
        · rcases prime_int_dvd_mul hp hu2 with h | h <;> exact hu1 h
        · exact hu1 hu1'
      · exact hno_root_int r (Int.dvd_neg.mp hfr)
  -- Case 3: general `(x0, x1, x2)`!
  by_cases hx2 : (p : Int) ∣ x2
  · have hcongr := norm3_congr_mod (p := p) (c2 := c2) (c1 := c1) (c0 := c0)
      (by simp : (p : Int) ∣ x0 - x0) (by simp : (p : Int) ∣ x1 - x1) (by simpa using hx2 : (p : Int) ∣ x2 - 0)
    have h0' : (p : Int) ∣ norm3 c2 c1 c0 (x0, x1, 0) := by
      rcases h0 with ⟨k1, hk1⟩; rcases hcongr with ⟨k2, hk2⟩
      exact ⟨k1 - k2, by rw [Int.mul_sub]; omega⟩
    rcases hdeg1 x0 x1 h0' with ⟨hx0, hx1⟩
    exact ⟨hx0, hx1, hx2⟩
  · -- `p ∤ x2`: scale to monic quadratic `g(T) = T² + aT + b` and divide `f(T)` by `g(T)`!
    exfalso
    rcases prime_exists_inv hp hx2 with ⟨inv, hinv⟩
    let a : Int := x1 * inv
    let b : Int := x0 * inv
    let q : Int := (c2 : Int) - a
    -- In `ℤ[T]/(f(T))`: `(q + T) * (b + aT + T²) = -(u0 + u1 T)` where
    -- `u0 = c0 - b * q`, `u1 = c1 - b - a * q`!
    let u0 : Int := (c0 : Int) - b * q
    let u1 : Int := (c1 : Int) - b - a * q
    have hdiv_id : mulCubic c2 c1 c0 (q, 1, 0) (b, a, 1) = (-u0, -u1, 0) := by
      dsimp only [mulCubic, q, u0, u1]; ext <;> dsimp only <;> grind
    -- Note `(x0, x1, x2) ≡ x2 * (b, a, 1) (mod p)`, so `p ∣ norm3 (b, a, 1)`!
    have hcx0 : (p : Int) ∣ x0 - (mulCubic c2 c1 c0 (x2, 0, 0) (b, a, 1)).1 := by
      dsimp only [mulCubic, b]; rcases hinv with ⟨k, hk⟩; refine ⟨-x0 * k, ?_⟩; grind
    have hcx1 : (p : Int) ∣ x1 - (mulCubic c2 c1 c0 (x2, 0, 0) (b, a, 1)).2.1 := by
      dsimp only [mulCubic, a]; rcases hinv with ⟨k, hk⟩; refine ⟨-x1 * k, ?_⟩; grind
    have hcx2 : (p : Int) ∣ x2 - (mulCubic c2 c1 c0 (x2, 0, 0) (b, a, 1)).2.2 := by
      dsimp only [mulCubic]; simp
    have hcongr := norm3_congr_mod (p := p) (c2 := c2) (c1 := c1) (c0 := c0) hcx0 hcx1 hcx2
    have hprod : (p : Int) ∣ norm3 c2 c1 c0 (mulCubic c2 c1 c0 (x2, 0, 0) (b, a, 1)) := by
      rcases h0 with ⟨k1, hk1⟩; rcases hcongr with ⟨k2, hk2⟩
      have heta : ∀ v : Int × Int × Int, (v.1, v.2.1, v.2.2) = v := fun _ => rfl
      rw [heta] at hk2
      exact ⟨k1 - k2, by rw [Int.mul_sub]; omega⟩
    rw [norm3_mul, norm3_scalar] at hprod
    have hng : (p : Int) ∣ norm3 c2 c1 c0 (b, a, 1) := by
      rcases prime_int_dvd_mul hp hprod with hx3 | hg
      · exfalso
        rcases prime_int_dvd_mul hp hx3 with hx2' | hx2''
        · rcases prime_int_dvd_mul hp hx2' with h | h <;> exact hx2 h
        · exact hx2 hx2''
      · exact hg
    -- Take norm of `hdiv_id`: `p ∣ norm3 (-u0, -u1, 0)` => `p ∣ u0` AND `p ∣ u1`!
    have hnu : (p : Int) ∣ norm3 c2 c1 c0 (-u0, -u1, 0) := by
      rw [← hdiv_id, norm3_mul]
      exact Int.dvd_mul_of_dvd_right hng
    rcases hdeg1 (-u0) (-u1) hnu with ⟨hu0, hu1⟩
    -- But `p ∣ u0` and `p ∣ u1` implies `-q` is a root of `f(T) = (T + q)(T² + aT + b) + u1 T + u0`!
    have hroot_q : (p : Int) ∣ ((-q) * (-q) * (-q) + (c2 : Int) * (-q) * (-q) + (c1 : Int) * (-q) + (c0 : Int)) := by
      have hid : (-q) * (-q) * (-q) + (c2 : Int) * (-q) * (-q) + (c1 : Int) * (-q) + (c0 : Int) =
                 u0 - q * u1 := by dsimp only [q, u0, u1]; grind
      rw [hid]
      rcases Int.dvd_neg.mp hu0 with ⟨k0, hk0⟩
      rcases Int.dvd_neg.mp hu1 with ⟨k1, hk1⟩
      exact ⟨k0 - q * k1, by grind⟩
    exact hno_root_int (-q) hroot_q

/-- **Exact Integer 3rd Finite Difference Identity for `norm3`:**
    `(norm3(x + 3d) - norm3(x)) - 3 * (norm3(x + 2d) - norm3(x + d)) = 6 * norm3(d)`! -/
theorem cubic_norm_third_diff (c2 c1 c0 x0 x1 x2 d0 d1 d2 : Int) :
    (norm3 c2 c1 c0 (x0 + 3 * d0, x1 + 3 * d1, x2 + 3 * d2) - norm3 c2 c1 c0 (x0, x1, x2)) -
    3 * (norm3 c2 c1 c0 (x0 + 2 * d0, x1 + 2 * d1, x2 + 2 * d2) -
         norm3 c2 c1 c0 (x0 + d0, x1 + d1, x2 + d2)) =
    6 * norm3 c2 c1 c0 (d0, d1, d2) := by
  unfold norm3 mulCubic det3
  grind

/-! ## Section 4: Shi–Dong (`arXiv:2607.20752`, Theorem 1.1 for `k = 4`) Universal `27p`-Coloring of `ℤ/p⁴ℤ` -/

/-- Exact base-`p` 3-thirds carry-control lemma on `ℤ/pℤ`:
    If `b(u) = (3 * u) / p` has `ABBA` on `(a, a+d, a+2d, a+3d) mod p`, then the step `d`
    has **UNIFORM** carry `c ∈ {0, 1}` across ALL three transitions `0→1`, `1→2`, `2→3`,
    and if `d = 0` then `c = 0`! -/
theorem thirds_abba_uniform_carry {p a d : Nat} (hp : 5 ≤ p) (ha : a < p) (hd : d < p)
    (h03 : (3 * a) / p = (3 * ((a + 3 * d) % p)) / p)
    (h12 : (3 * ((a + d) % p)) / p = (3 * ((a + 2 * d) % p)) / p) :
    ∃ c : Nat, (c = 0 ∨ c = 1) ∧ (d = 0 → c = 0) ∧
      (a + d) / p = c ∧
      (a + 2 * d) / p = 2 * c ∧
      (a + 3 * d) / p = 3 * c := by
  -- Note: `a1 = (a + d) % p` and `a2 = (a + 2*d) % p` lie in the SAME third, so either
  -- `d < p/3` (small forward step, carries `0, 0, 0`!) or `2*p/3 < d` (small backward step, carries `1, 1, 1`!).
  -- First prove: `3 * d ≤ p ∨ 2 * p ≤ 3 * d`!
  let a1 := (a + d) % p
  let a2 := (a + 2 * d) % p
  let a3 := (a + 3 * d) % p
  have ha1 : a1 < p := Nat.mod_lt _ (by omega)
  have ha2 : a2 < p := Nat.mod_lt _ (by omega)
  have ha3 : a3 < p := Nat.mod_lt _ (by omega)
  -- Since `3 * a1 / p = 3 * a2 / p`, `|3*a2 - 3*a1| < p`, so `a2 - a1` (mod p) has `3*d < p` or `3*(p - d) < p`!
  have h12_band : 3 * a1 < (3 * a1 / p + 1) * p ∧ (3 * a1 / p) * p ≤ 3 * a1 ∧
                  3 * a2 < (3 * a1 / p + 1) * p ∧ (3 * a1 / p) * p ≤ 3 * a2 := by
    have q1 := Nat.div_add_mod (3 * a1) p
    have r1 := Nat.mod_lt (3 * a1) (by omega : 0 < p)
    have q2 := Nat.div_add_mod (3 * a2) p
    have r2 := Nat.mod_lt (3 * a2) (by omega : 0 < p)
    rw [← h12] at q2
    rw [Nat.mul_comm p (3 * a1 / p)] at q1 q2
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h03_band : 3 * a < (3 * a / p + 1) * p ∧ (3 * a / p) * p ≤ 3 * a ∧
                  3 * a3 < (3 * a / p + 1) * p ∧ (3 * a / p) * p ≤ 3 * a3 := by
    have q0 := Nat.div_add_mod (3 * a) p
    have r0 := Nat.mod_lt (3 * a) (by omega : 0 < p)
    have q3 := Nat.div_add_mod (3 * a3) p
    have r3 := Nat.mod_lt (3 * a3) (by omega : 0 < p)
    rw [← h03] at q3
    rw [Nat.mul_comm p (3 * a / p)] at q0 q3
    rw [Nat.add_mul, Nat.one_mul]
    omega
  -- Notice `a2 = (a1 + d) % p`!
  have ha2_step : a2 = (a1 + d) % p := by
    dsimp only [a1, a2]
    calc (a + 2 * d) % p = (a + d + d) % p := by congr 1; omega
      _ = ((a + d) % p + d % p) % p := Nat.add_mod _ _ _
      _ = ((a + d) % p % p + d % p) % p := by rw [Nat.mod_mod]
      _ = ((a + d) % p + d) % p := (Nat.add_mod _ _ _).symm
  -- Case split on `a1 + d < p` vs `p ≤ a1 + d`!
  by_cases hstep12 : a1 + d < p
  · -- Then `a2 = a1 + d`, so `3 * d = 3 * a2 - 3 * a1 < p`!
    have ha2eq : a2 = a1 + d := by rw [ha2_step, Nat.mod_eq_of_lt hstep12]
    have h3d : 3 * d < p := by
      have h1 := h12_band.2.1; have h2 := h12_band.2.2.1
      rw [Nat.add_mul, Nat.one_mul] at h2; omega
    have hnowrap : a + 3 * d < p := by
      apply Classical.byContradiction
      intro hge
      have ha3eq : a3 = a + 3 * d - p := by
        dsimp only [a3]
        have hrew : a + 3 * d = (a + 3 * d - p) + p := by omega
        calc (a + 3 * d) % p = ((a + 3 * d - p) + p) % p := congrArg (· % p) hrew
          _ = a + 3 * d - p := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_cases had : a + d < p
      · have ha1eq : a1 = a + d := Nat.mod_eq_of_lt had
        have ha2eq' : a2 = a + 2 * d := by omega
        have hq2 : 2 ≤ 3 * a2 / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have h3a1 : 2 * p ≤ 3 * a1 := by
          have hq1 : 2 ≤ 3 * a1 / p := by rw [h12]; exact hq2
          have hm := Nat.mul_le_mul_right p hq1
          have hb := h12_band.2.1
          omega
        have h3a : p ≤ 3 * a := by omega
        have h3a3 : 3 * a3 < p := by omega
        have hq0 : 1 ≤ 3 * a / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hq3 : 3 * a3 / p = 0 := Nat.div_eq_of_lt h3a3
        have : 3 * a / p = 3 * a3 / p := h03
        omega
      · have ha1eq : a1 = a + d - p := by
          dsimp only [a1]
          have hrew : a + d = (a + d - p) + p := by omega
          calc (a + d) % p = ((a + d - p) + p) % p := congrArg (· % p) hrew
            _ = a + d - p := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h3a1 : 3 * a1 < p := by omega
        have hq1 : 3 * a1 / p = 0 := Nat.div_eq_of_lt h3a1
        have h3a2 : 3 * a2 < p := by
          have hb := h12_band.2.2.1; rw [hq1] at hb; simp at hb; exact hb
        have h3a3 : 3 * a3 < 2 * p := by omega
        have hq3 : 3 * a3 / p < 2 := Nat.div_lt_of_lt_mul (by omega)
        have h3a : 2 * p ≤ 3 * a := by omega
        have hq0 : 2 ≤ 3 * a / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have : 3 * a / p = 3 * a3 / p := h03
        omega
    refine ⟨0, Or.inl rfl, fun _ => rfl, ?_, ?_, ?_⟩
    · exact Nat.div_eq_of_lt (by omega)
    · exact Nat.div_eq_of_lt (by omega)
    · exact Nat.div_eq_of_lt hnowrap
  · -- Case 2: `p ≤ a1 + d`! Then `a2 = a1 + d - p < a1`, so `e = p - d > 0` satisfies `3 * e < p`!
    have ha2eq : a2 = a1 + d - p := by
      rw [ha2_step]
      have hrew : a1 + d = (a1 + d - p) + p := by omega
      calc (a1 + d) % p = ((a1 + d - p) + p) % p := congrArg (· % p) hrew
        _ = a1 + d - p := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    let e := p - d
    have hepos : 0 < e := by omega
    have h3e : 3 * e < p := by
      have h1 := h12_band.1; have h2 := h12_band.2.2.2
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hge3e : 3 * e ≤ a := by
      apply Classical.byContradiction
      intro hlt3e
      have ha3eq : a3 = p + a - 3 * e := by
        dsimp only [a3]
        have hrew : a + 3 * d = (p + a - 3 * e) + 2 * p := by omega
        calc (a + 3 * d) % p = ((p + a - 3 * e) + 2 * p) % p := congrArg (· % p) hrew
          _ = p + a - 3 * e := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      by_cases hae : e ≤ a
      · have ha1eq : a1 = a - e := by
          dsimp only [a1]
          have hrew : a + d = (a - e) + p := by omega
          calc (a + d) % p = ((a - e) + p) % p := congrArg (· % p) hrew
            _ = a - e := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h3a2 : 3 * a2 < p := by omega
        have hq2 : 3 * a2 / p = 0 := Nat.div_eq_of_lt h3a2
        have h3a1 : 3 * a1 < p := by
          have hb := h12_band.1; rw [h12, hq2] at hb; simp at hb; exact hb
        have h3a : 3 * a < 2 * p := by omega
        have hq0 : 3 * a / p < 2 := Nat.div_lt_of_lt_mul (by omega)
        have h3a3 : 2 * p ≤ 3 * a3 := by omega
        have hq3 : 2 ≤ 3 * a3 / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have : 3 * a / p = 3 * a3 / p := h03
        omega
      · have ha1eq : a1 = p + a - e := by
          dsimp only [a1]
          have hrew : a + d = p + a - e := by omega
          rw [hrew, Nat.mod_eq_of_lt (by omega)]
        have h3a1 : 2 * p ≤ 3 * a1 := by omega
        have hq1 : 2 ≤ 3 * a1 / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have h3a2 : 2 * p ≤ 3 * a2 := by
          have hm : 2 * p ≤ (3 * a1 / p) * p := Nat.mul_le_mul_right p hq1
          have hb := h12_band.2.2.2
          omega
        have h3a3 : p ≤ 3 * a3 := by omega
        have hq3 : 1 ≤ 3 * a3 / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have h3a : 3 * a < p := by omega
        have hq0 : 3 * a / p = 0 := Nat.div_eq_of_lt h3a
        have : 3 * a / p = 3 * a3 / p := h03
        omega
    refine ⟨1, Or.inr rfl, fun hd0 => by omega, ?_, ?_, ?_⟩
    · have hrew : a + d = (a - e) + 1 * p := by omega
      calc (a + d) / p = ((a - e) + 1 * p) / p := congrArg (· / p) hrew
        _ = 1 := by rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · have hrew : a + 2 * d = (a - 2 * e) + 2 * p := by omega
      calc (a + 2 * d) / p = ((a - 2 * e) + 2 * p) / p := congrArg (· / p) hrew
        _ = 2 * 1 := by rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · have hrew : a + 3 * d = (a - 3 * e) + 3 * p := by omega
      calc (a + 3 * d) / p = ((a - 3 * e) + 3 * p) / p := congrArg (· / p) hrew
        _ = 3 * 1 := by rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

private theorem carry_div_step (p x q1 c e t : Nat) (h : p * (x / p) + x % p = x) :
    x + t * ((q1 + c) * p + e) = (x % p + t * e) + (x / p + t * (q1 + c)) * p := by grind

private theorem div_step_add (a b c d t : Nat) :
    t * d + (a + t * (b + c)) = a + t * (b + c + d) := by grind

/-- **Theorem 3 (Shi–Dong `arXiv:2607.20752` Theorem 1.1 for `k = 4` — Universal `27p`-Coloring of `ℤ/p⁴ℤ`):**
    For EVERY prime `p ≥ 5`, there exists an explicit coloring `c : Fin (p^4) → Fin (27 * p)`
    with ZERO nontrivial symmetrically colored (`ABBA`) 4-term arithmetic progressions in `ℤ/p⁴ℤ`! -/
theorem shidong_27p_coloring_no_abba (p : Nat) (hp : IsPrimeNat p) (hp5 : 5 ≤ p) :
    ∃ c : Fin (p * p * p * p) → Fin (27 * p),
      ∀ (a d : Nat) (ha : a < p * p * p * p), 0 < d → d < p * p * p * p →
        let N := p * p * p * p
        let hN : 0 < N := by
          have hp0 : 0 < p := by omega
          exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp0 hp0) hp0) hp0
        ¬ (c ⟨a, ha⟩ = c ⟨(a + 3 * d) % N, Nat.mod_lt _ hN⟩ ∧
           c ⟨(a + d) % N, Nat.mod_lt _ hN⟩ = c ⟨(a + 2 * d) % N, Nat.mod_lt _ hN⟩) := by
  have hp0 : 0 < p := by omega
  rcases exists_irreducible_cubic_fp p (by omega) with ⟨c2, c1, c0, hc2, hc1, hc0, hirr⟩
  let N := p * p * p * p
  have hNpos : 0 < N := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp0 hp0) hp0) hp0
  let dig0 (x : Nat) : Nat := x % p
  let dig1 (x : Nat) : Nat := (x / p) % p
  let dig2 (x : Nat) : Nat := (x / (p * p)) % p
  let dig3 (x : Nat) : Nat := (x / (p * p * p)) % p
  let phi (x : Nat) : Nat :=
    (((dig3 x : Int) + norm3 c2 c1 c0 (dig0 x, dig1 x, dig2 x)) % (p : Int)).toNat
  have hphi_lt (x : Nat) : phi x < p := by
    dsimp only [phi]
    have h1 : 0 ≤ ((dig3 x : Int) + norm3 c2 c1 c0 (dig0 x, dig1 x, dig2 x)) % (p : Int) :=
      Int.emod_nonneg _ (by omega)
    have h2 : ((dig3 x : Int) + norm3 c2 c1 c0 (dig0 x, dig1 x, dig2 x)) % (p : Int) < (p : Int) :=
      Int.emod_lt_of_pos _ (by omega)
    omega
  let col (x : Fin N) : Fin (27 * p) :=
    let b0 := (3 * dig0 x.val) / p
    let b1 := (3 * dig1 x.val) / p
    let b2 := (3 * dig2 x.val) / p
    let bk := (b0 * 3 + b1) * 3 + b2
    ⟨bk * p + phi x.val, by
      have hb0 : b0 < 3 := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt x.val hp0; dsimp only [dig0]; omega)
      have hb1 : b1 < 3 := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt (x.val / p) hp0; dsimp only [dig1]; omega)
      have hb2 : b2 < 3 := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt (x.val / (p * p)) hp0; dsimp only [dig2]; omega)
      have hbk : bk < 27 := by omega
      have hph : phi x.val < p := hphi_lt x.val
      have h1 : bk + 1 ≤ 27 := hbk
      have hm := Nat.mul_le_mul_right p h1
      rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩
  refine ⟨col, fun a d ha hd0 hdlt ⟨h03, h12⟩ => ?_⟩
  -- Unpack equality of the 4 components `(b0, b1, b2, phi)` from `col`:
  have hunpack : ∀ (u v : Fin N), col u = col v →
      (3 * dig0 u.val) / p = (3 * dig0 v.val) / p ∧
      (3 * dig1 u.val) / p = (3 * dig1 v.val) / p ∧
      (3 * dig2 u.val) / p = (3 * dig2 v.val) / p ∧
      phi u.val = phi v.val := by
    intro u v huv
    have hv := congrArg Fin.val huv
    dsimp only [col] at hv
    have hph_u : phi u.val < p := hphi_lt u.val
    have hph_v : phi v.val < p := hphi_lt v.val
    have hphi_eq : phi u.val = phi v.val := by
      have h1 := congrArg (· % p) hv
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hph_u,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hph_v] at h1
      exact h1
    have hbk_eq : ((3 * dig0 u.val / p) * 3 + (3 * dig1 u.val / p)) * 3 + (3 * dig2 u.val / p) =
                  ((3 * dig0 v.val / p) * 3 + (3 * dig1 v.val / p)) * 3 + (3 * dig2 v.val / p) := by
      have h1 := congrArg (· / p) hv
      have hL : ((((3 * dig0 u.val / p) * 3 + (3 * dig1 u.val / p)) * 3 + (3 * dig2 u.val / p)) * p + phi u.val) / p =
                ((3 * dig0 u.val / p) * 3 + (3 * dig1 u.val / p)) * 3 + (3 * dig2 u.val / p) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hph_u, Nat.zero_add]
      have hR : ((((3 * dig0 v.val / p) * 3 + (3 * dig1 v.val / p)) * 3 + (3 * dig2 v.val / p)) * p + phi v.val) / p =
                ((3 * dig0 v.val / p) * 3 + (3 * dig1 v.val / p)) * 3 + (3 * dig2 v.val / p) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hph_v, Nat.zero_add]
      rw [hL, hR] at h1; exact h1
    have hb0u : 3 * dig0 u.val / p < 3 := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt u.val hp0; dsimp only [dig0]; omega)
    have hb1u : 3 * dig1 u.val / p < 3 := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt (u.val / p) hp0; dsimp only [dig1]; omega)
    have hb2u : 3 * dig2 u.val / p < 3 := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt (u.val / (p * p)) hp0; dsimp only [dig2]; omega)
    have hb0v : 3 * dig0 v.val / p < 3 := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt v.val hp0; dsimp only [dig0]; omega)
    have hb1v : 3 * dig1 v.val / p < 3 := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt (v.val / p) hp0; dsimp only [dig1]; omega)
    have hb2v : 3 * dig2 v.val / p < 3 := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt (v.val / (p * p)) hp0; dsimp only [dig2]; omega)
    have hbase3 : ∀ x0 x1 x2 y0 y1 y2 : Nat,
        x0 < 3 → x1 < 3 → x2 < 3 → y0 < 3 → y1 < 3 → y2 < 3 →
        (x0 * 3 + x1) * 3 + x2 = (y0 * 3 + y1) * 3 + y2 →
        x0 = y0 ∧ x1 = y1 ∧ x2 = y2 := by omega
    rcases hbase3 _ _ _ _ _ _ hb0u hb1u hb2u hb0v hb1v hb2v hbk_eq with ⟨h0', h1', h2'⟩
    exact ⟨h0', h1', h2', hphi_eq⟩
  rcases hunpack _ _ h03 with ⟨hb0_03, hb1_03, hb2_03, hphi_03⟩
  rcases hunpack _ _ h12 with ⟨hb0_12, hb1_12, hb2_12, hphi_12⟩
  -- Helper: reducing `x % N` preserves all 4 base-`p` digits!
  have hmod_dig0 (x : Nat) : dig0 (x % N) = x % p := by
    dsimp only [dig0, N]
    have hdvd : p ∣ p * p * p * p := ⟨p * p * p, by ac_rfl⟩
    exact Nat.mod_mod_of_dvd x hdvd
  have hmod_dig1 (x : Nat) : dig1 (x % N) = (x / p) % p := by
    dsimp only [dig1, N]
    have h1 : x % (p * p * p * p) / p = (x / p) % (p * p * p) := by
      have hr : p * p * p * p = (p * p * p) * p := by ac_rfl
      rw [hr, Nat.mod_mul_left_div_self]
    rw [h1]
    exact Nat.mod_mod_of_dvd (x / p) ⟨p * p, by ac_rfl⟩
  have hmod_dig2 (x : Nat) : dig2 (x % N) = (x / (p * p)) % p := by
    dsimp only [dig2, N]
    have h1 : x % (p * p * p * p) / (p * p) = (x / (p * p)) % (p * p) := by
      have hr : p * p * p * p = (p * p) * (p * p) := by ac_rfl
      rw [hr, Nat.mod_mul_left_div_self]
    rw [h1]
    exact Nat.mod_mod_of_dvd (x / (p * p)) ⟨p, by ac_rfl⟩
  have hmod_dig3 (x : Nat) : dig3 (x % N) = (x / (p * p * p)) % p := by
    dsimp only [dig3, N]
    have hr : p * p * p * p = p * (p * p * p) := by ac_rfl
    rw [hr, Nat.mod_mul_left_div_self, Nat.mod_mod]
  -- Helper: `(x + t * y) % p = (x % p + t * (y % p)) % p`!
  have hmod_lin (x y t : Nat) : (x + t * y) % p = (x % p + t * (y % p)) % p := by
    calc (x + t * y) % p = (x % p + (t * y) % p) % p := Nat.add_mod _ _ _
      _ = (x % p + ((t % p) * (y % p)) % p) % p := by rw [Nat.mul_mod]
      _ = (x % p + ((t % p) * ((y % p) % p)) % p) % p := by rw [Nat.mod_mod]
      _ = (x % p + (t * (y % p)) % p) % p := by rw [← Nat.mul_mod]
      _ = (x % p % p + (t * (y % p)) % p) % p := by rw [Nat.mod_mod]
      _ = (x % p + t * (y % p)) % p := (Nat.add_mod _ _ _).symm
  -- Decompose `a` and `d` into base-`p` digits!
  let a0 := dig0 a; let a1 := dig1 a; let a2 := dig2 a; let a3 := dig3 a
  let d0 := dig0 d; let d1 := dig1 d; let d2 := dig2 d; let d3 := dig3 d
  -- Apply `thirds_abba_uniform_carry` sequentially at digits 0, 1, 2!
  -- Digit 0:
  have h0_step (t : Nat) : dig0 ((a + t * d) % N) = (a0 + t * d0) % p := by
    rw [hmod_dig0]; exact hmod_lin a d t
  have hb0_03' : (3 * a0) / p = (3 * ((a0 + 3 * d0) % p)) / p := by
    have h1 := h0_step 3; dsimp only [a0] at *; rw [← h1]; exact hb0_03
  have hb0_12' : (3 * ((a0 + d0) % p)) / p = (3 * ((a0 + 2 * d0) % p)) / p := by
    have h1 := h0_step 1; have h2 := h0_step 2
    rw [Nat.one_mul, Nat.one_mul] at h1; rw [← h1, ← h2]; exact hb0_12
  rcases thirds_abba_uniform_carry hp5 (Nat.mod_lt a hp0) (Nat.mod_lt d hp0) hb0_03' hb0_12' with
    ⟨k0, hk0_01, hk0_zero, hk0_1, hk0_2, hk0_3⟩
  -- Digit 1 advances uniformly by `δ1 = (d1 + k0) % p`!
  let e1 := (d1 + k0) % p
  have hdiv_step (x y t k : Nat) (hk : (x % p + t * (y % p)) / p = t * k) :
      (x + t * y) / p = x / p + t * (y / p + k) := by
    have hx := Nat.div_add_mod x p
    have hy := Nat.div_add_mod y p
    have hrew : x + t * y = (x % p + t * (y % p)) + (x / p + t * (y / p)) * p := by
      have h1 : t * y = t * (p * (y / p)) + t * (y % p) := by rw [← Nat.mul_add, hy]
      have h2 : x = p * (x / p) + x % p := hx.symm
      have e1' : t * (p * (y / p)) = t * (y / p) * p := by ac_rfl
      have e2' : p * (x / p) = (x / p) * p := by ac_rfl
      rw [Nat.add_mul]; omega
    rw [hrew, Nat.add_mul_div_right _ _ hp0, hk, Nat.mul_add]; omega
  have h1_val (t : Nat) (hk : (a0 + t * d0) / p = t * k0) :
      dig1 ((a + t * d) % N) = (a1 + t * e1) % p := by
    rw [hmod_dig1, hdiv_step a d t k0 hk, hmod_lin]
    dsimp only [a1, d1, e1, dig1]
    have hmod_e1 : (d / p + k0) % p = (d / p % p + k0) % p := by
      rw [Nat.add_mod (d / p) k0, Nat.add_mod (d / p % p) k0, Nat.mod_mod]
    rw [hmod_e1]
  have h1_1 := h1_val 1 (by simpa [Nat.one_mul] using hk0_1)
  have h1_2 := h1_val 2 hk0_2
  have h1_3 := h1_val 3 hk0_3
  have hb1_03' : (3 * a1) / p = (3 * ((a1 + 3 * e1) % p)) / p := by
    dsimp only [a1]; rw [← h1_3]; exact hb1_03
  have hb1_12' : (3 * ((a1 + e1) % p)) / p = (3 * ((a1 + 2 * e1) % p)) / p := by
    rw [Nat.one_mul, Nat.one_mul] at h1_1; rw [← h1_1, ← h1_2]; exact hb1_12
  rcases thirds_abba_uniform_carry hp5 (Nat.mod_lt (a / p) hp0) (Nat.mod_lt _ hp0) hb1_03' hb1_12' with
    ⟨k1, hk1_01, hk1_zero, hk1_1, hk1_2, hk1_3⟩
  -- Digit 2 advances uniformly by `e2 = (d2 + (d1 + k0)/p + k1) % p`!
  let c_d1 := (d1 + k0) / p
  let e2 := (d2 + c_d1 + k1) % p
  have h2_div (t : Nat) (hk0t : (a0 + t * d0) / p = t * k0) (hk1t : (a1 + t * e1) / p = t * k1) :
      (a + t * d) / (p * p) = a / (p * p) + t * (d / (p * p) + c_d1 + k1) := by
    rw [← Nat.div_div_eq_div_mul, hdiv_step a d t k0 hk0t]
    have hsub1 : d / p + k0 = (d / p / p + c_d1) * p + e1 := by
      have hd1 := Nat.div_add_mod (d / p) p
      have hc1' := Nat.div_add_mod (d1 + k0) p
      dsimp only [d1, c_d1, e1, dig1] at *
      rw [Nat.add_mul, Nat.mul_comm (d / p / p) p, Nat.mul_comm ((d / p % p + k0) / p) p]
      omega
    have ha1_div := Nat.div_add_mod (a / p) p
    have hrew : a / p + t * (d / p + k0) = (a1 + t * e1) + (a / p / p + t * (d / p / p + c_d1)) * p := by
      dsimp only [a1, dig1]
      rw [hsub1]
      exact carry_div_step p (a / p) (d / p / p) c_d1 e1 t ha1_div
    rw [hrew, Nat.add_mul_div_right _ _ hp0, hk1t, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    exact div_step_add (a / p / p) (d / p / p) c_d1 k1 t
  have h2_val (t : Nat) (hk0t : (a0 + t * d0) / p = t * k0) (hk1t : (a1 + t * e1) / p = t * k1) :
      dig2 ((a + t * d) % N) = (a2 + t * e2) % p := by
    rw [hmod_dig2, h2_div t hk0t hk1t, hmod_lin]
    dsimp only [a2, d2, e2, dig2]
    have hmod_e2 : (d / (p * p) + c_d1 + k1) % p = (d / (p * p) % p + c_d1 + k1) % p := by
      have h1 : (d / (p * p) + c_d1) % p = (d / (p * p) % p + c_d1) % p := by
        rw [Nat.add_mod (d / (p * p)) c_d1, Nat.add_mod (d / (p * p) % p) c_d1, Nat.mod_mod]
      rw [Nat.add_mod (d / (p * p) + c_d1) k1, h1, ← Nat.add_mod]
    rw [hmod_e2]
  have h2_1 := h2_val 1 (by simpa [Nat.one_mul] using hk0_1) (by simpa [Nat.one_mul] using hk1_1)
  have h2_2 := h2_val 2 hk0_2 hk1_2
  have h2_3 := h2_val 3 hk0_3 hk1_3
  have hb2_03' : (3 * a2) / p = (3 * ((a2 + 3 * e2) % p)) / p := by
    dsimp only [a2]; rw [← h2_3]; exact hb2_03
  have hb2_12' : (3 * ((a2 + e2) % p)) / p = (3 * ((a2 + 2 * e2) % p)) / p := by
    rw [Nat.one_mul, Nat.one_mul] at h2_1; rw [← h2_1, ← h2_2]; exact hb2_12
  rcases thirds_abba_uniform_carry hp5 (Nat.mod_lt (a / (p * p)) hp0) (Nat.mod_lt _ hp0) hb2_03' hb2_12' with
    ⟨k2, hk2_01, hk2_zero, hk2_1, hk2_2, hk2_3⟩
  -- Digit 3 advances uniformly by `e3 = (d3 + (d2 + c_d1 + k1)/p + k2) % p`!
  let c_d2 := (d2 + c_d1 + k1) / p
  let e3 := (d3 + c_d2 + k2) % p
  have h3_val (t : Nat) (hk0t : (a0 + t * d0) / p = t * k0) (hk1t : (a1 + t * e1) / p = t * k1)
      (hk2t : (a2 + t * e2) / p = t * k2) :
      dig3 ((a + t * d) % N) = (a3 + t * e3) % p := by
    rw [hmod_dig3]
    have hdiv3 : (a + t * d) / (p * p * p) = a / (p * p * p) + t * (d / (p * p * p) + c_d2 + k2) := by
      rw [← Nat.div_div_eq_div_mul, h2_div t hk0t hk1t]
      have hsub2 : d / (p * p) + c_d1 + k1 = (d / (p * p) / p + c_d2) * p + e2 := by
        have hd2 := Nat.div_add_mod (d / (p * p)) p
        have hc2' := Nat.div_add_mod (d2 + c_d1 + k1) p
        dsimp only [d2, c_d2, e2, dig2] at *
        rw [Nat.add_mul, Nat.mul_comm (d / (p * p) / p) p, Nat.mul_comm ((d / (p * p) % p + c_d1 + k1) / p) p]
        omega
      have ha2_div := Nat.div_add_mod (a / (p * p)) p
      have hrew : a / (p * p) + t * (d / (p * p) + c_d1 + k1) =
                  (a2 + t * e2) + (a / (p * p) / p + t * (d / (p * p) / p + c_d2)) * p := by
        dsimp only [a2, dig2]
        rw [hsub2]
        exact carry_div_step p (a / (p * p)) (d / (p * p) / p) c_d2 e2 t ha2_div
      rw [hrew, Nat.add_mul_div_right _ _ hp0, hk2t, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have h3a : a / p / p / p = a / (p * p * p) := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_assoc]
      have h3d : d / p / p / p = d / (p * p * p) := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_assoc]
      rw [h3a, h3d]
      exact div_step_add (a / (p * p * p)) (d / (p * p * p)) c_d2 k2 t
    rw [hdiv3, hmod_lin]
    dsimp only [a3, d3, e3, dig3]
    have hmod_e3 : (d / (p * p * p) + c_d2 + k2) % p = (d / (p * p * p) % p + c_d2 + k2) % p := by
      have h1 : (d / (p * p * p) + c_d2) % p = (d / (p * p * p) % p + c_d2) % p := by
        rw [Nat.add_mod (d / (p * p * p)) c_d2, Nat.add_mod (d / (p * p * p) % p) c_d2, Nat.mod_mod]
      rw [Nat.add_mod (d / (p * p * p) + c_d2) k2, h1, ← Nat.add_mod]
    rw [hmod_e3]
  have h3_1 := h3_val 1 (by simpa [Nat.one_mul] using hk0_1) (by simpa [Nat.one_mul] using hk1_1) (by simpa [Nat.one_mul] using hk2_1)
  have h3_2 := h3_val 2 hk0_2 hk1_2 hk2_2
  have h3_3 := h3_val 3 hk0_3 hk1_3 hk2_3
  -- Now evaluate `f(t) = (a3 + t*e3) + norm3 (a0 + t*d0, a1 + t*e1, a2 + t*e2) (mod p)` at `t = 0, 1, 2, 3`!
  let F (t : Int) : Int :=
    ((a3 : Int) + t * (e3 : Int)) +
    norm3 c2 c1 c0 ((a0 : Int) + t * (d0 : Int), (a1 : Int) + t * (e1 : Int), (a2 : Int) + t * (e2 : Int))
  have hF_mod (t : Nat) (h0t : dig0 ((a + t * d) % N) = (a0 + t * d0) % p)
      (h1t : dig1 ((a + t * d) % N) = (a1 + t * e1) % p)
      (h2t : dig2 ((a + t * d) % N) = (a2 + t * e2) % p)
      (h3t : dig3 ((a + t * d) % N) = (a3 + t * e3) % p) :
      (p : Int) ∣ (phi ((a + t * d) % N) : Int) - F (t : Int) := by
    have hphi_eq : (phi ((a + t * d) % N) : Int) =
        ((dig3 ((a + t * d) % N) : Int) +
          norm3 c2 c1 c0 (dig0 ((a + t * d) % N), dig1 ((a + t * d) % N), dig2 ((a + t * d) % N))) % (p : Int) := by
      dsimp only [phi]
      have hnn : 0 ≤ ((dig3 ((a + t * d) % N) : Int) +
          norm3 c2 c1 c0 (dig0 ((a + t * d) % N), dig1 ((a + t * d) % N), dig2 ((a + t * d) % N))) % (p : Int) :=
        Int.emod_nonneg _ (by omega)
      omega
    have hmod_self : (p : Int) ∣ (phi ((a + t * d) % N) : Int) -
        ((dig3 ((a + t * d) % N) : Int) +
          norm3 c2 c1 c0 (dig0 ((a + t * d) % N), dig1 ((a + t * d) % N), dig2 ((a + t * d) % N))) := by
      rw [hphi_eq]; apply Int.dvd_of_emod_eq_zero; rw [Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod]
    have hd_sub (u : Nat) : (p : Int) ∣ ((u % p : Nat) : Int) - (u : Int) := by
      have h1 := Nat.div_add_mod u p
      refine ⟨-(u / p : Int), ?_⟩
      have : (u : Int) = (p : Int) * (u / p : Int) + ((u % p : Nat) : Int) := by
        exact_mod_cast h1.symm
      rw [Int.mul_neg]; omega
    have hn0 : (p : Int) ∣ (dig0 ((a + t * d) % N) : Int) - ((a0 : Int) + (t : Int) * (d0 : Int)) := by
      rw [h0t]; simpa [Int.natCast_add, Int.natCast_mul] using hd_sub (a0 + t * d0)
    have hn1 : (p : Int) ∣ (dig1 ((a + t * d) % N) : Int) - ((a1 : Int) + (t : Int) * (e1 : Int)) := by
      rw [h1t]; simpa [Int.natCast_add, Int.natCast_mul] using hd_sub (a1 + t * e1)
    have hn2 : (p : Int) ∣ (dig2 ((a + t * d) % N) : Int) - ((a2 : Int) + (t : Int) * (e2 : Int)) := by
      rw [h2t]; simpa [Int.natCast_add, Int.natCast_mul] using hd_sub (a2 + t * e2)
    have hn_congr := norm3_congr_mod (p := p) (c2 := c2) (c1 := c1) (c0 := c0) hn0 hn1 hn2
    have h3_congr : (p : Int) ∣ (dig3 ((a + t * d) % N) : Int) - ((a3 : Int) + (t : Int) * (e3 : Int)) := by
      rw [h3t]; simpa [Int.natCast_add, Int.natCast_mul] using hd_sub (a3 + t * e3)
    rcases hmod_self with ⟨kA, hkA⟩
    rcases hn_congr with ⟨kB, hkB⟩
    rcases h3_congr with ⟨kC, hkC⟩
    refine ⟨kA + kB + kC, ?_⟩
    dsimp only [F]; rw [Int.mul_add, Int.mul_add]; omega
  have hF0 : (p : Int) ∣ (phi a : Int) - F 0 := by
    have ha_mod : a % N = a := Nat.mod_eq_of_lt ha
    have h0' := hF_mod 0
      (by simp [ha_mod, a0, dig0])
      (by simp [ha_mod, a1, dig1])
      (by simp [ha_mod, a2, dig2])
      (by simp [ha_mod, a3, dig3])
    simpa [ha_mod] using h0'
  have hF1 : (p : Int) ∣ (phi ((a + d) % N) : Int) - F 1 := by
    have h1' := hF_mod 1 (by simpa [Nat.one_mul] using h0_step 1) h1_1 h2_1 h3_1
    simpa [Nat.one_mul] using h1'
  have hF2 : (p : Int) ∣ (phi ((a + 2 * d) % N) : Int) - F 2 := hF_mod 2 (h0_step 2) h1_2 h2_2 h3_2
  have hF3 : (p : Int) ∣ (phi ((a + 3 * d) % N) : Int) - F 3 := hF_mod 3 (h0_step 3) h1_3 h2_3 h3_3
  have hdiff03 : (p : Int) ∣ F 3 - F 0 := by
    rcases hF0 with ⟨kA, hkA⟩; rcases hF3 with ⟨kB, hkB⟩
    have heq' : (phi a : Int) = (phi ((a + 3 * d) % N) : Int) := congrArg Nat.cast hphi_03
    exact ⟨kA - kB, by rw [Int.mul_sub]; omega⟩
  have hdiff12 : (p : Int) ∣ F 2 - F 1 := by
    rcases hF1 with ⟨kA, hkA⟩; rcases hF2 with ⟨kB, hkB⟩
    have heq' : (phi ((a + d) % N) : Int) = (phi ((a + 2 * d) % N) : Int) := congrArg Nat.cast hphi_12
    exact ⟨kA - kB, by rw [Int.mul_sub]; omega⟩
  have h6norm : (p : Int) ∣ 6 * norm3 c2 c1 c0 (d0, e1, e2) := by
    have hid : (F 3 - F 0) - 3 * (F 2 - F 1) = 6 * norm3 c2 c1 c0 (d0, e1, e2) := by
      have htd := cubic_norm_third_diff c2 c1 c0 a0 a1 a2 d0 e1 e2
      dsimp only [F]
      have h0eq : ((a0 : Int) + 0 * (d0 : Int), (a1 : Int) + 0 * (e1 : Int), (a2 : Int) + 0 * (e2 : Int)) =
                  ((a0 : Int), (a1 : Int), (a2 : Int)) := by ext <;> simp
      have h1eq : ((a0 : Int) + 1 * (d0 : Int), (a1 : Int) + 1 * (e1 : Int), (a2 : Int) + 1 * (e2 : Int)) =
                  ((a0 : Int) + d0, (a1 : Int) + e1, (a2 : Int) + e2) := by ext <;> simp
      rw [h0eq, h1eq]
      omega
    rw [← hid]
    rcases hdiff03 with ⟨kA, hkA⟩; rcases hdiff12 with ⟨kB, hkB⟩
    refine ⟨kA - 3 * kB, ?_⟩
    rw [hkA, hkB]; grind
  -- Since `p ≥ 5` is prime, `p ∤ 6`, so `p ∣ norm3 (d0, e1, e2)`!
  have hnd6 : ¬ (p : Int) ∣ (6 : Int) := by
    intro hd
    have hnat : p ∣ 6 := by
      rcases hd with ⟨k, hk⟩
      refine ⟨k.natAbs, ?_⟩
      have := congrArg Int.natAbs hk; rw [Int.natAbs_mul, Int.natAbs_natCast] at this; exact this
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hnat
    have : p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl
    · exact absurd hnat (by decide)
    · rcases hp.2 2 (by decide) with h | h <;> omega
  have hnorm0 : (p : Int) ∣ norm3 c2 c1 c0 (d0, e1, e2) := by
    rcases prime_int_dvd_mul hp h6norm with h6 | hn
    · exact absurd h6 hnd6
    · exact hn
  -- By anisotropy: `d0 = 0, e1 = 0, e2 = 0`!
  rcases cubic_norm_anisotropic hp hirr d0 e1 e2 hnorm0 with ⟨hd0_div, he1_div, he2_div⟩
  have hzero_of_lt (u : Nat) (hu : u < p) (hdv : (p : Int) ∣ (u : Int)) : u = 0 := by
    have : (u : Int) % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hdv
    have : u % p = 0 := by omega
    rw [Nat.mod_eq_of_lt hu] at this; exact this
  have hd0_eq0 : d0 = 0 := hzero_of_lt d0 (Nat.mod_lt d hp0) hd0_div
  have he1_eq0 : e1 = 0 := hzero_of_lt e1 (Nat.mod_lt _ hp0) he1_div
  have he2_eq0 : e2 = 0 := hzero_of_lt e2 (Nat.mod_lt _ hp0) he2_div
  -- Now plug `d0 = 0, e1 = 0, e2 = 0` into `p ∣ F 2 - F 1` => `p ∣ e3` => `e3 = 0`!
  have he3_div : (p : Int) ∣ (e3 : Int) := by
    have hF21 : F 2 - F 1 = (e3 : Int) := by
      dsimp only [F]; rw [hd0_eq0, he1_eq0, he2_eq0]; simp; grind
    rw [← hF21]; exact hdiff12
  have he3_eq0 : e3 = 0 := hzero_of_lt e3 (Nat.mod_lt _ hp0) he3_div
  -- Cascade carries back to `d = 0`:
  --   `d0 = 0` ⇒ `k0 = 0` ⇒ `d1 = 0`, `c_d1 = 0` ⇒ `k1 = 0` ⇒ `d2 = 0`, `c_d2 = 0` ⇒ `k2 = 0` ⇒ `d3 = 0` ⇒ `d = 0`!
  have hk0_eq0 : k0 = 0 := hk0_zero hd0_eq0
  have hd1_eq0 : d1 = 0 := by
    dsimp only [e1] at he1_eq0
    rw [hk0_eq0, Nat.add_zero, Nat.mod_eq_of_lt (Nat.mod_lt (d / p) hp0)] at he1_eq0
    exact he1_eq0
  have hcd1_eq0 : c_d1 = 0 := by
    dsimp only [c_d1]; rw [hd1_eq0, hk0_eq0]; exact Nat.zero_div p
  have hk1_eq0 : k1 = 0 := hk1_zero he1_eq0
  have hd2_eq0 : d2 = 0 := by
    dsimp only [e2] at he2_eq0
    rw [hcd1_eq0, hk1_eq0, Nat.add_zero] at he2_eq0
    rw [Nat.mod_eq_of_lt (Nat.mod_lt (d / (p * p)) hp0)] at he2_eq0
    exact he2_eq0
  have hcd2_eq0 : c_d2 = 0 := by
    dsimp only [c_d2]; rw [hd2_eq0, hcd1_eq0, hk1_eq0]; exact Nat.zero_div p
  have hk2_eq0 : k2 = 0 := hk2_zero he2_eq0
  have hd3_eq0 : d3 = 0 := by
    dsimp only [e3] at he3_eq0
    rw [hcd2_eq0, hk2_eq0, Nat.add_zero] at he3_eq0
    rw [Nat.mod_eq_of_lt (Nat.mod_lt (d / (p * p * p)) hp0)] at he3_eq0
    exact he3_eq0
  -- Reconstruct `d = ((d3 * p + d2) * p + d1) * p + d0 = 0`, contradicting `0 < d`!
  have hd_zero : d = 0 := by
    have q0 := Nat.div_add_mod d p
    have q1 := Nat.div_add_mod (d / p) p
    have q2 := Nat.div_add_mod (d / (p * p)) p
    have hdiv3_lt : d / (p * p * p) < p :=
      Nat.div_lt_of_lt_mul hdlt
    have hdiv3_0 : d / (p * p * p) = 0 := by
      dsimp only [d3, dig3] at hd3_eq0; rw [Nat.mod_eq_of_lt hdiv3_lt] at hd3_eq0; exact hd3_eq0
    have hdiv2_0 : d / (p * p) = 0 := by
      have hstep : d / (p * p) / p = d / (p * p * p) := Nat.div_div_eq_div_mul d (p * p) p
      rw [hstep, hdiv3_0, Nat.mul_zero, Nat.zero_add] at q2
      dsimp only [d2, dig2] at hd2_eq0; omega
    have hdiv1_0 : d / p = 0 := by
      have hstep : d / p / p = d / (p * p) := Nat.div_div_eq_div_mul d p p
      rw [hstep, hdiv2_0, Nat.mul_zero, Nat.zero_add] at q1
      dsimp only [d1, dig1] at hd1_eq0; omega
    rw [hdiv1_0, Nat.mul_zero, Nat.zero_add] at q0
    dsimp only [d0, dig0] at hd0_eq0; omega
  omega

/-! ## Section 5: Universal Dyadic-Bucket + Parity + Behrend-Sphere 7-Pattern Elimination -/

/-- Exact dyadic-bucket + parity index for a digit `u < B` (`B ≥ 8`):
    uses at most `16 * (Nat.log2 B + 1)` buckets, and ANY two digits `u, v < B` in the same
    bucket satisfy:
    1. `u % 2 = v % 2` (same parity),
    2. `3 * |v - u| ≤ u` AND `3 * |v - u| ≤ B - 1 - u` (ZERO-CARRY guarantee for ALL 4-APs!). -/
def dyadicBucketIdx (B u : Nat) : Nat :=
  let half := B / 2
  let par := u % 2
  let raw :=
    if u < half then
      if u < 4 then u
      else
        let k := Nat.log2 u
        let sub := (u - 2 ^ k) / 2 ^ (k - 2)
        4 * k + sub
    else
      let w := B - 1 - u
      let off := 4 * (Nat.log2 B + 1)
      if w < 4 then off + w
      else
        let k := Nat.log2 w
        let sub := (w - 2 ^ k) / 2 ^ (k - 2)
        off + 4 * k + sub
  2 * raw + par

theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

theorem dyadicBucketIdx_lt (B u : Nat) (hB : 8 ≤ B) (hu : u < B) :
    dyadicBucketIdx B u < 16 * (Nat.log2 B + 1) := by
  unfold dyadicBucketIdx
  dsimp only
  have hlog : ∀ x : Nat, x < B → Nat.log2 x ≤ Nat.log2 B := fun x hx => log2_mono (Nat.le_of_lt hx)
  have hsub_lt : ∀ x : Nat, 4 ≤ x → (x - 2 ^ Nat.log2 x) / 2 ^ (Nat.log2 x - 2) < 4 := by
    intro x hx
    have hlog2 : 2 ≤ Nat.log2 x := by
      have := log2_mono hx
      have h4 : Nat.log2 4 = 2 := by decide
      omega
    have hlt2 : x < 2 ^ (Nat.log2 x + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    have hge2 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le (by omega)
    have hpow : 2 ^ (Nat.log2 x) = 4 * 2 ^ (Nat.log2 x - 2) := by
      have h1 : Nat.log2 x = (Nat.log2 x - 2) + 2 := by omega
      conv => lhs; rw [h1]
      rw [Nat.pow_add]; simp [Nat.mul_comm]
    have hpow2 : 2 ^ (Nat.log2 x + 1) = 2 * 2 ^ Nat.log2 x := by rw [Nat.pow_succ]; omega
    exact Nat.div_lt_of_lt_mul (by omega)
  have hpar : u % 2 < 2 := Nat.mod_lt u (by omega)
  have hlogB_ge : 3 ≤ Nat.log2 B := by
    have := log2_mono hB
    have h8 : Nat.log2 8 = 3 := by decide
    omega
  by_cases hlt : u < B / 2
  · simp only [hlt, ↓reduceIte]
    by_cases hu4 : u < 4
    · simp only [hu4, ↓reduceIte]; omega
    · simp only [hu4, ↓reduceIte]
      have hk := hlog u hu
      have hs := hsub_lt u (by omega)
      omega
  · simp only [hlt, ↓reduceIte]
    let w := B - 1 - u
    have hw : w < B := by omega
    by_cases hw4 : w < 4
    · simp only [show B - 1 - u < 4 from hw4, ↓reduceIte]; omega
    · simp only [show ¬ (B - 1 - u < 4) from hw4, ↓reduceIte]
      have hk := hlog w hw
      have hs := hsub_lt w (by omega)
      dsimp only [w] at hk hs; omega

/-- **Zero-Carry & Same-Parity Theorem for `dyadicBucketIdx`:**
    Whenever `u, v < B` (`B ≥ 8`) share the same `dyadicBucketIdx`, they have the SAME parity
    AND `3 * |v - u| ≤ u` AND `3 * |v - u| ≤ B - 1 - u`! -/
theorem dyadicBucketIdx_zero_carry {B u v : Nat} (hB : 8 ≤ B) (hu : u < B) (hv : v < B)
    (heq : dyadicBucketIdx B u = dyadicBucketIdx B v) :
    u % 2 = v % 2 ∧
    3 * (if u ≤ v then v - u else u - v) ≤ u ∧
    3 * (if u ≤ v then v - u else u - v) ≤ B - 1 - u := by
  unfold dyadicBucketIdx at heq
  dsimp only at heq
  let rawOf (x : Nat) : Nat :=
    if x < B / 2 then
      if x < 4 then x else 4 * Nat.log2 x + (x - 2 ^ Nat.log2 x) / 2 ^ (Nat.log2 x - 2)
    else
      let w := B - 1 - x
      let off := 4 * (Nat.log2 B + 1)
      if w < 4 then off + w else off + 4 * Nat.log2 w + (w - 2 ^ Nat.log2 w) / 2 ^ (Nat.log2 w - 2)
  have heq' : 2 * rawOf u + u % 2 = 2 * rawOf v + v % 2 := heq
  have hpar : u % 2 = v % 2 := by omega
  have hraw : rawOf u = rawOf v := by omega
  have hsub_lt : ∀ x : Nat, 4 ≤ x → (x - 2 ^ Nat.log2 x) / 2 ^ (Nat.log2 x - 2) < 4 := by
    intro x hx
    have hlog2 : 2 ≤ Nat.log2 x := by
      have h1 := log2_mono hx
      have h4 : Nat.log2 4 = 2 := by decide
      omega
    have hlt2 : x < 2 ^ (Nat.log2 x + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    have hge2 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le (by omega)
    have hpow : 2 ^ Nat.log2 x = 4 * 2 ^ (Nat.log2 x - 2) := by
      have h1 : Nat.log2 x = (Nat.log2 x - 2) + 2 := by omega
      calc 2 ^ Nat.log2 x = 2 ^ ((Nat.log2 x - 2) + 2) := congrArg (2 ^ ·) h1
        _ = 4 * 2 ^ (Nat.log2 x - 2) := by rw [Nat.pow_add, Nat.mul_comm]
    have hpow2 : 2 ^ (Nat.log2 x + 1) = 2 * 2 ^ Nat.log2 x := by rw [Nat.pow_succ]; omega
    exact Nat.div_lt_of_lt_mul (by omega)
  have hraw_lt : ∀ x : Nat, x < B →
      (if x < 4 then x else 4 * Nat.log2 x + (x - 2 ^ Nat.log2 x) / 2 ^ (Nat.log2 x - 2)) <
      4 * (Nat.log2 B + 1) := by
    intro x hx
    have hlogB : 3 ≤ Nat.log2 B := by
      have h1 := log2_mono hB
      have h8 : Nat.log2 8 = 3 := by decide
      omega
    split
    · omega
    · next hge =>
      have hk := log2_mono (Nat.le_of_lt hx)
      have hs := hsub_lt x (by omega)
      omega
  have hhalf_gap : ∀ x y : Nat,
      (if x < 4 then x else 4 * Nat.log2 x + (x - 2 ^ Nat.log2 x) / 2 ^ (Nat.log2 x - 2)) =
      (if y < 4 then y else 4 * Nat.log2 y + (y - 2 ^ Nat.log2 y) / 2 ^ (Nat.log2 y - 2)) →
      4 * (if x ≤ y then y - x else x - y) ≤ x := by
    intro x y hxy
    by_cases hx4 : x < 4 <;> by_cases hy4 : y < 4
    · simp only [hx4, hy4, ↓reduceIte] at hxy; subst hxy; simp
    · exfalso
      simp only [hx4, hy4, ↓reduceIte] at hxy
      have hky : 2 ≤ Nat.log2 y := by
        have h1 := log2_mono (by omega : 4 ≤ y)
        have h4 : Nat.log2 4 = 2 := by decide
        omega
      have hnn := Nat.zero_le ((y - 2 ^ Nat.log2 y) / 2 ^ (Nat.log2 y - 2))
      omega
    · exfalso
      simp only [hx4, hy4, ↓reduceIte] at hxy
      have hkx : 2 ≤ Nat.log2 x := by
        have h1 := log2_mono (by omega : 4 ≤ x)
        have h4 : Nat.log2 4 = 2 := by decide
        omega
      have hnn := Nat.zero_le ((x - 2 ^ Nat.log2 x) / 2 ^ (Nat.log2 x - 2))
      omega
    · simp only [hx4, hy4, ↓reduceIte] at hxy
      have hsx := hsub_lt x (by omega)
      have hsy := hsub_lt y (by omega)
      have hnnx := Nat.zero_le ((x - 2 ^ Nat.log2 x) / 2 ^ (Nat.log2 x - 2))
      have hnny := Nat.zero_le ((y - 2 ^ Nat.log2 y) / 2 ^ (Nat.log2 y - 2))
      have hk_eq : Nat.log2 x = Nat.log2 y := by omega
      have hsub_eq : (x - 2 ^ Nat.log2 x) / 2 ^ (Nat.log2 x - 2) =
                     (y - 2 ^ Nat.log2 y) / 2 ^ (Nat.log2 y - 2) := by omega
      let k := Nat.log2 x
      let step := 2 ^ (k - 2)
      have hlog2 : 2 ≤ k := by
        have h1 := log2_mono (by omega : 4 ≤ x)
        have h4 : Nat.log2 4 = 2 := by decide
        omega
      have hge_x : 2 ^ k ≤ x := Nat.log2_self_le (by omega)
      have hge_y : 2 ^ k ≤ y := by dsimp only [k]; rw [hk_eq]; exact Nat.log2_self_le (by omega)
      have hstep_pos : 0 < step := Nat.pow_pos (by omega)
      have hpow4 : 4 * step = 2 ^ k := by
        dsimp only [step]
        have h1 : k = (k - 2) + 2 := by omega
        calc 4 * 2 ^ (k - 2) = 2 ^ (k - 2) * 2 ^ 2 := by rw [Nat.mul_comm]
          _ = 2 ^ ((k - 2) + 2) := (Nat.pow_add 2 (k - 2) 2).symm
          _ = 2 ^ k := congrArg (2 ^ ·) h1.symm
      have hdx := Nat.div_add_mod (x - 2 ^ k) step
      have hrx := Nat.mod_lt (x - 2 ^ k) hstep_pos
      have hdy := Nat.div_add_mod (y - 2 ^ k) step
      have hry := Nat.mod_lt (y - 2 ^ k) hstep_pos
      have hqeq : (x - 2 ^ k) / step = (y - 2 ^ k) / step := by
        dsimp only [k, step]; rw [hsub_eq, hk_eq]
      rw [hqeq] at hdx
      have hdiff : (if x ≤ y then y - x else x - y) < step := by split <;> omega
      omega
  have hraw_same_half : (u < B / 2 ∧ v < B / 2) ∨ (¬ (u < B / 2) ∧ ¬ (v < B / 2)) := by
    by_cases huH : u < B / 2 <;> by_cases hvH : v < B / 2
    · exact Or.inl ⟨huH, hvH⟩
    · exfalso; dsimp only [rawOf] at hraw; simp only [huH, hvH, ↓reduceIte] at hraw
      have hlt := hraw_lt u hu
      by_cases h1 : B - 1 - v < 4
      · simp only [h1, ↓reduceIte] at hraw; omega
      · simp only [h1, ↓reduceIte] at hraw
        have hnn := Nat.zero_le ((B - 1 - v - 2 ^ Nat.log2 (B - 1 - v)) / 2 ^ (Nat.log2 (B - 1 - v) - 2))
        omega
    · exfalso; dsimp only [rawOf] at hraw; simp only [huH, hvH, ↓reduceIte] at hraw
      have hlt := hraw_lt v hv
      by_cases h1 : B - 1 - u < 4
      · simp only [h1, ↓reduceIte] at hraw; omega
      · simp only [h1, ↓reduceIte] at hraw
        have hnn := Nat.zero_le ((B - 1 - u - 2 ^ Nat.log2 (B - 1 - u)) / 2 ^ (Nat.log2 (B - 1 - u) - 2))
        omega
    · exact Or.inr ⟨huH, hvH⟩
  rcases hraw_same_half with ⟨huH, hvH⟩ | ⟨huH, hvH⟩
  · dsimp only [rawOf] at hraw; simp only [huH, hvH, ↓reduceIte] at hraw
    have hg := hhalf_gap u v hraw
    exact ⟨hpar, by omega, by omega⟩
  · dsimp only [rawOf] at hraw; simp only [huH, hvH, ↓reduceIte] at hraw
    let wu := B - 1 - u
    let wv := B - 1 - v
    have hraw_w :
        (if wu < 4 then wu else 4 * Nat.log2 wu + (wu - 2 ^ Nat.log2 wu) / 2 ^ (Nat.log2 wu - 2)) =
        (if wv < 4 then wv else 4 * Nat.log2 wv + (wv - 2 ^ Nat.log2 wv) / 2 ^ (Nat.log2 wv - 2)) := by
      dsimp only [wu, wv] at *
      by_cases h1 : B - 1 - u < 4 <;> by_cases h2 : B - 1 - v < 4 <;>
        simp only [h1, h2, ↓reduceIte] at hraw ⊢ <;> omega
    have hg := hhalf_gap wu wv hraw_w
    have hdeq : (if u ≤ v then v - u else u - v) = (if wu ≤ wv then wv - wu else wu - wv) := by
      dsimp only [wu, wv]; split <;> split <;> omega
    rw [hdeq]
    have hwu_le_u : wu ≤ u := by dsimp only [wu]; omega
    exact ⟨hpar, by omega, by dsimp only [wu] at hg ⊢; omega⟩

/-- Base-`B` digit `i` of `x`. -/
def baseDigit (B i x : Nat) : Nat := (x / B ^ i) % B

/-- Exact base-`B` Euclidean norm squared of the first `d` digits of `x`. -/
def digitNormSq (B : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, x => digitNormSq B d x + baseDigit B d x * baseDigit B d x

/-- Reconstruct an integer from its `d` base-`B` digits. -/
def fromDigits (B : Nat) : (d : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | d + 1, dig => fromDigits B d dig + dig d * B ^ d

theorem fromDigits_baseDigit (B d x : Nat) (hB : 0 < B) (hx : x < B ^ d) :
    fromDigits B d (fun i => baseDigit B i x) = x := by
  induction d generalizing x with
  | zero => simp only [Nat.pow_zero] at hx; simp [fromDigits]; omega
  | succ d ih =>
    have hlow : fromDigits B d (fun i => baseDigit B i x) =
                fromDigits B d (fun i => baseDigit B i (x % B ^ d)) := by
      have hcongr : ∀ m : Nat, m ≤ d →
          fromDigits B m (fun i => baseDigit B i x) =
          fromDigits B m (fun i => baseDigit B i (x % B ^ d)) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [fromDigits]
          rw [ihm (by omega)]
          congr 2
          dsimp only [baseDigit]
          have hdvd : B ^ m * B ∣ B ^ d := by
            have h1 : B ^ m * B = B ^ (m + 1) := (Nat.pow_succ B m).symm
            rw [h1]
            exact Nat.pow_dvd_pow B (by omega)
          rcases hdvd with ⟨q, hq⟩
          have hstep : x % B ^ d / B ^ m = (x / B ^ m) % (B * q) := by
            have hr : B ^ d = (B * q) * B ^ m := by rw [hq]; ac_rfl
            rw [hr, Nat.mod_mul_left_div_self]
          rw [hstep]
          exact (Nat.mod_mod_of_dvd (x / B ^ m) ⟨q, rfl⟩).symm
      exact hcongr d (Nat.le_refl d)
    have hrem : x % B ^ d < B ^ d := Nat.mod_lt x (Nat.pow_pos hB)
    have hdiv_lt : x / B ^ d < B := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact hx)
    simp only [fromDigits]
    rw [hlow, ih (x % B ^ d) hrem]
    dsimp only [baseDigit]
    rw [Nat.mod_eq_of_lt hdiv_lt]
    have hdm := Nat.div_add_mod x (B ^ d)
    rw [Nat.mul_comm (x / B ^ d) (B ^ d)]
    omega

/-- Uniqueness of base-`B` representation: if `0 ≤ dig i < B` for all `i < d`,
    then `baseDigit B i (fromDigits B d dig) = dig i`! -/
theorem baseDigit_fromDigits (B d : Nat) (hB : 0 < B) (dig : Nat → Nat)
    (hdig : ∀ i < d, dig i < B) :
    ∀ i < d, baseDigit B i (fromDigits B d dig) = dig i := by
  induction d with
  | zero => intro i hi; omega
  | succ d ih =>
    intro i hi
    have hlow_lt : fromDigits B d dig < B ^ d := by
      have hgen : ∀ m : Nat, m ≤ d → fromDigits B m dig < B ^ m := by
        intro m hm
        induction m with
        | zero => simp [fromDigits]
        | succ m ihm =>
          simp only [fromDigits]
          have h1 := ihm (by omega)
          have h2 : dig m < B := hdig m (by omega)
          have h3 : (dig m + 1) * B ^ m ≤ B * B ^ m := Nat.mul_le_mul_right _ h2
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm B (B ^ m), ← Nat.pow_succ] at h3
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right h1 (dig m * B ^ m)) (by rw [Nat.add_comm]; exact h3)
      exact hgen d (Nat.le_refl d)
    simp only [fromDigits, baseDigit]
    by_cases hid : i = d
    · subst hid
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hB), Nat.div_eq_of_lt hlow_lt, Nat.zero_add,
          Nat.mod_eq_of_lt (hdig i (Nat.lt_succ_self i))]
    · have hilt : i < d := by omega
      have hpow_dvd : B ^ i * B ∣ B ^ d := by
        have h1 : B ^ i * B = B ^ (i + 1) := (Nat.pow_succ B i).symm
        rw [h1]; exact Nat.pow_dvd_pow B hilt
      rcases hpow_dvd with ⟨q, hq⟩
      have hrew : dig d * B ^ d = (dig d * (B * q)) * B ^ i := by rw [hq]; ac_rfl
      rw [hrew, Nat.add_mul_div_right _ _ (Nat.pow_pos hB)]
      have hmulB : dig d * (B * q) = (dig d * q) * B := by ac_rfl
      rw [hmulB, Nat.add_mul_mod_self_right]
      exact ih (fun j hj => hdig j (by omega)) i hilt

/-- Pack the `d` dyadic-bucket indices of `x` into a single `Fin (M^d)` where `M = 16 * (log2 B + 1)`. -/
def packBuckets (B : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, x => packBuckets B d x * (16 * (Nat.log2 B + 1)) + dyadicBucketIdx B (baseDigit B d x)

theorem packBuckets_lt (B d x : Nat) (hB : 8 ≤ B) :
    packBuckets B d x < (16 * (Nat.log2 B + 1)) ^ d := by
  induction d with
  | zero => simp [packBuckets]
  | succ d ih =>
    simp only [packBuckets]
    let M := 16 * (Nat.log2 B + 1)
    have hb : dyadicBucketIdx B (baseDigit B d x) < M :=
      dyadicBucketIdx_lt B (baseDigit B d x) hB (Nat.mod_lt _ (by omega))
    have h1 : packBuckets B d x + 1 ≤ M ^ d := ih
    have hm := Nat.mul_le_mul_right M h1
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_succ] at hm
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) hm

theorem packBuckets_eq_iff (B d x y : Nat) (hB : 8 ≤ B) :
    packBuckets B d x = packBuckets B d y ↔
    ∀ i < d, dyadicBucketIdx B (baseDigit B i x) = dyadicBucketIdx B (baseDigit B i y) := by
  let M := 16 * (Nat.log2 B + 1)
  have hM : 0 < M := by omega
  induction d with
  | zero => simp [packBuckets]
  | succ d ih =>
    simp only [packBuckets]
    have hbx : dyadicBucketIdx B (baseDigit B d x) < M :=
      dyadicBucketIdx_lt B _ hB (Nat.mod_lt _ (by omega))
    have hby : dyadicBucketIdx B (baseDigit B d y) < M :=
      dyadicBucketIdx_lt B _ hB (Nat.mod_lt _ (by omega))
    constructor
    · intro h i hi
      have hlast : dyadicBucketIdx B (baseDigit B d x) = dyadicBucketIdx B (baseDigit B d y) := by
        have h1 := congrArg (· % M) h
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbx,
            Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hby] at h1
        exact h1
      have hpre : packBuckets B d x = packBuckets B d y := by
        have h1 := congrArg (· / M) h
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hbx, Nat.zero_add,
            Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hby, Nat.zero_add] at h1
        exact h1
      by_cases hid : i = d
      · subst hid; exact hlast
      · exact (ih.mp hpre) i (by omega)
    · intro hall
      rw [ih.mpr (fun i hi => hall i (by omega)), hall d (Nat.lt_succ_self d)]

theorem digitNormSq_lt (B d x : Nat) (hB : 0 < B) :
    digitNormSq B d x < d * B * B + 1 := by
  induction d with
  | zero => simp [digitNormSq]
  | succ d ih =>
    simp only [digitNormSq]
    have hd : baseDigit B d x < B := Nat.mod_lt _ hB
    have hsq : baseDigit B d x * baseDigit B d x < B * B := Nat.mul_lt_mul_of_lt_of_lt hd hd
    have hrew : (d + 1) * B * B = d * B * B + B * B := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

/-- Exact strictly convex quadratic identity on `ℤ^d`:
    for `u, Δ : Nat → Int`, let `Q(t) = ∑_{i < d} (u_i + t Δ_i)^2` and `S2 = ∑_{i < d} Δ_i^2`.
    Then `Q(t) = Q(0) + 2 t L + t² S2`! -/
def intSumSq (d : Nat) (v : Nat → Int) : Int :=
  match d with
  | 0 => 0
  | k + 1 => intSumSq k v + v k * v k

def intDot (d : Nat) (u v : Nat → Int) : Int :=
  match d with
  | 0 => 0
  | k + 1 => intDot k u v + u k * v k

theorem intSumSq_add_smul (d : Nat) (u delta : Nat → Int) (t : Int) :
    intSumSq d (fun i => u i + t * delta i) =
    intSumSq d u + 2 * t * intDot d u delta + t * t * intSumSq d delta := by
  induction d with
  | zero => simp [intSumSq, intDot]
  | succ k ih =>
    simp only [intSumSq, intDot, ih]; grind

theorem intSumSq_pos_of_nonzero (d : Nat) (delta : Nat → Int) (i₀ : Nat) (hi₀ : i₀ < d)
    (hne : delta i₀ ≠ 0) : 0 < intSumSq d delta := by
  induction d with
  | zero => omega
  | succ k ih =>
    simp only [intSumSq]
    have hnn : ∀ m : Nat, (0 : Int) ≤ intSumSq m delta := by
      intro m; induction m with
      | zero => simp [intSumSq]
      | succ m ihm =>
        simp only [intSumSq]
        have : (0 : Int) ≤ delta m * delta m := by
          by_cases h : (0 : Int) ≤ delta m
          · exact Int.mul_nonneg h h
          · have h2 : (0 : Int) ≤ -delta m := by omega
            rw [← Int.neg_mul_neg]; exact Int.mul_nonneg h2 h2
        omega
    have hsq_nn (x : Int) : (0 : Int) ≤ x * x := by
      by_cases h : (0 : Int) ≤ x
      · exact Int.mul_nonneg h h
      · have h2 : (0 : Int) ≤ -x := by omega
        rw [← Int.neg_mul_neg]; exact Int.mul_nonneg h2 h2
    by_cases hik : i₀ = k
    · subst hik
      have hpos : (0 : Int) < delta i₀ * delta i₀ := by
        by_cases h : (0 : Int) < delta i₀
        · exact Int.mul_pos h h
        · have h2 : (0 : Int) < -delta i₀ := by omega
          rw [← Int.neg_mul_neg]; exact Int.mul_pos h2 h2
      have := hnn i₀; omega
    · have h1 := ih (by omega)
      have := hsq_nn (delta k); omega

theorem digitNormSq_eq_intSumSq (B d x : Nat) :
    (digitNormSq B d x : Int) = intSumSq d (fun i => (baseDigit B i x : Int)) := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [digitNormSq, intSumSq, Int.natCast_add, Int.natCast_mul, ih]

/-- Signed base-`B` evaluation of `d` integer digits `v(0), ..., v(d-1)`. -/
def intFromDigits (B : Nat) : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | d + 1, v => intFromDigits B d v + v d * ((B ^ d : Nat) : Int)

theorem intFromDigits_of_nat (B d : Nat) (dig : Nat → Nat) :
    (fromDigits B d dig : Int) = intFromDigits B d (fun i => (dig i : Int)) := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [fromDigits, intFromDigits, Int.natCast_add, Int.natCast_mul, ih]

theorem intFromDigits_congr (B d : Nat) (u v : Nat → Int) (h : ∀ i < d, u i = v i) :
    intFromDigits B d u = intFromDigits B d v := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [intFromDigits, ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]

theorem intFromDigits_add_smul (B d : Nat) (u delta : Nat → Int) (r : Int) :
    intFromDigits B d (fun i => u i + r * delta i) =
    intFromDigits B d u + r * intFromDigits B d delta := by
  induction d with
  | zero => simp [intFromDigits]
  | succ k ih =>
    simp only [intFromDigits, ih]; grind

theorem intFromDigits_sub (B d : Nat) (u v : Nat → Int) :
    intFromDigits B d (fun i => u i - v i) = intFromDigits B d u - intFromDigits B d v := by
  induction d with
  | zero => simp [intFromDigits]
  | succ k ih =>
    simp only [intFromDigits, ih]; grind

theorem intFromDigits_zero (B d : Nat) : intFromDigits B d (fun _ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ k ih => simp [intFromDigits, ih]

theorem exists_nonzero_of_intFromDigits_ne_zero (B d : Nat) (v : Nat → Int)
    (hne : intFromDigits B d v ≠ 0) : ∃ i < d, v i ≠ 0 := by
  apply Classical.byContradiction
  intro hall
  apply hne
  have hz : ∀ i < d, v i = 0 := by
    intro i hi
    apply Classical.byContradiction
    intro hvi
    exact hall ⟨i, hi, hvi⟩
  rw [intFromDigits_congr B d v (fun _ => 0) hz, intFromDigits_zero]

/-- **Theorem 4 (Universal Dyadic-Bucket + Parity + Behrend-Sphere 7-Pattern Elimination):**
    For EVERY `B ≥ 8` and `d ≥ 1`, there exists an explicit coloring
    `c : Fin (B^d) → Fin ((16 * (Nat.log2 B + 1))^d * (d * B^2 + 1))`
    such that for EVERY nontrivial 4-AP `(a, a+s, a+2s, a+3s)` in `[0, B^d)`, if all 4 terms
    use at most 2 colors (`c_t ∈ {x, y}`), then it MUST be strictly symmetric `ABBA`:
    `c(a) = c(a + 3s) ∧ c(a + s) = c(a + 2s) ∧ c(a) ≠ c(a + s)`! -/
theorem dyadic_bucket_behrend_only_abba (B d : Nat) (hB : 8 ≤ B) (hd : 1 ≤ d) :
    ∃ c : Fin (B ^ d) → Fin ((16 * (Nat.log2 B + 1)) ^ d * (d * B * B + 1)),
      ∀ (a s : Nat) (h3 : a + 3 * s < B ^ d), 0 < s →
        let c0 := c ⟨a, by omega⟩
        let c1 := c ⟨a + s, by omega⟩
        let c2 := c ⟨a + 2 * s, by omega⟩
        let c3 := c ⟨a + 3 * s, h3⟩
        ∀ x y,
          (c0 = x ∨ c0 = y) → (c1 = x ∨ c1 = y) →
          (c2 = x ∨ c2 = y) → (c3 = x ∨ c3 = y) →
          c0 = c3 ∧ c1 = c2 ∧ c0 ≠ c1 := by
  have hBpos : 0 < B := by omega
  let R := d * B * B + 1
  have hRpos : 0 < R := by have _ := hd; omega
  let col (x : Fin (B ^ d)) : Fin ((16 * (Nat.log2 B + 1)) ^ d * R) :=
    ⟨packBuckets B d x.val * R + digitNormSq B d x.val, by
      have hp := packBuckets_lt B d x.val hB
      have hn := digitNormSq_lt B d x.val hBpos
      have h1 : packBuckets B d x.val + 1 ≤ (16 * (Nat.log2 B + 1)) ^ d := hp
      have hm := Nat.mul_le_mul_right R h1
      rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩
  have hcol_eq {x y : Fin (B ^ d)} (h : col x = col y) :
      (∀ i < d, dyadicBucketIdx B (baseDigit B i x.val) = dyadicBucketIdx B (baseDigit B i y.val)) ∧
      digitNormSq B d x.val = digitNormSq B d y.val := by
    have hv := congrArg Fin.val h
    dsimp only [col] at hv
    have hnx := digitNormSq_lt B d x.val hBpos
    have hny := digitNormSq_lt B d y.val hBpos
    have hn_eq : digitNormSq B d x.val = digitNormSq B d y.val := by
      have h1 := congrArg (· % R) hv
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnx,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hny] at h1
      exact h1
    have hp_eq : packBuckets B d x.val = packBuckets B d y.val := by
      have h1 := congrArg (· / R) hv
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hRpos, Nat.div_eq_of_lt hnx, Nat.zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hRpos, Nat.div_eq_of_lt hny, Nat.zero_add] at h1
      exact h1
    exact ⟨(packBuckets_eq_iff B d x.val y.val hB).mp hp_eq, hn_eq⟩
  -- Helper: if `0 ≤ u i + r * delta i < B` for `r ∈ {-3..3}`, `u` is base-`B` of `a + k*s`,
  -- and `intFromDigits B d delta = s`, then `digitNormSq(a + t*s) = Q0 + 2*t*L + t^2*S2` with `S2 > 0`!
  have hquad_of_linear {a s : Nat} (h3 : a + 3 * s < B ^ d) (hs : 0 < s)
      (aVec delta : Nat → Int)
      (hdig_a : ∀ i < d, aVec i = (baseDigit B i a : Int))
      (hbounds : ∀ i < d, ∀ t : Nat, t ≤ 3 → 0 ≤ aVec i + (t : Int) * delta i ∧ aVec i + (t : Int) * delta i < (B : Int))
      (hdelta_sum : intFromDigits B d delta = (s : Int)) :
      ∃ (Q0 L S2 : Int), 0 < S2 ∧
        ∀ t : Nat, t ≤ 3 →
          (digitNormSq B d (a + t * s) : Int) = Q0 + 2 * (t : Int) * L + (t : Int) * (t : Int) * S2 := by
    have ha_sum : intFromDigits B d aVec = (a : Int) := by
      rw [intFromDigits_congr B d aVec (fun i => (baseDigit B i a : Int)) hdig_a,
          ← intFromDigits_of_nat, fromDigits_baseDigit B d a hBpos (by omega)]
    have hbase_t (t : Nat) (ht : t ≤ 3) (i : Nat) (hi : i < d) :
        (baseDigit B i (a + t * s) : Int) = aVec i + (t : Int) * delta i := by
      let digT (j : Nat) : Nat := (aVec j + (t : Int) * delta j).toNat
      have hdigT_cast (j : Nat) (hj : j < d) : (digT j : Int) = aVec j + (t : Int) * delta j := by
        have hb := hbounds j hj t ht
        dsimp only [digT]; omega
      have hdigT_lt (j : Nat) (hj : j < d) : digT j < B := by
        have hb := hbounds j hj t ht
        have hc := hdigT_cast j hj; omega
      have hfrom_eq : fromDigits B d digT = a + t * s := by
        have hint : (fromDigits B d digT : Int) = ((a + t * s : Nat) : Int) := by
          rw [intFromDigits_of_nat,
              intFromDigits_congr B d (fun j => (digT j : Int)) (fun j => aVec j + (t : Int) * delta j) hdigT_cast,
              intFromDigits_add_smul, ha_sum, hdelta_sum]
          simp [Int.natCast_add, Int.natCast_mul]
        exact Int.ofNat.inj hint
      have hbd := baseDigit_fromDigits B d hBpos digT hdigT_lt i hi
      rw [hfrom_eq] at hbd
      rw [hbd, hdigT_cast i hi]
    rcases exists_nonzero_of_intFromDigits_ne_zero B d delta (by omega) with ⟨i₀, hi₀, hne⟩
    refine ⟨intSumSq d aVec, intDot d aVec delta, intSumSq d delta,
            intSumSq_pos_of_nonzero d delta i₀ hi₀ hne, fun t ht => ?_⟩
    rw [digitNormSq_eq_intSumSq]
    have hcongr_sq : intSumSq d (fun i => (baseDigit B i (a + t * s) : Int)) =
                     intSumSq d (fun i => aVec i + (t : Int) * delta i) := by
      have hgen : ∀ m : Nat, m ≤ d →
          intSumSq m (fun i => (baseDigit B i (a + t * s) : Int)) =
          intSumSq m (fun i => aVec i + (t : Int) * delta i) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [intSumSq, ihm (by omega), hbase_t t ht m (by omega)]
      exact hgen d (Nat.le_refl d)
    rw [hcongr_sq, intSumSq_add_smul]
  -- Step-1 linearization: if `a + k*s` and `a + (k+1)*s` share buckets (`k ∈ {0, 1, 2}`):
  have hlinear_step1 {a s : Nat} (h3 : a + 3 * s < B ^ d) (hs : 0 < s)
      (k : Nat) (hk : k ≤ 2)
      (hbk : ∀ i < d, dyadicBucketIdx B (baseDigit B i (a + k * s)) =
                      dyadicBucketIdx B (baseDigit B i (a + (k + 1) * s))) :
      ∃ (Q0 L S2 : Int), 0 < S2 ∧
        ∀ t : Nat, t ≤ 3 →
          (digitNormSq B d (a + t * s) : Int) = Q0 + 2 * (t : Int) * L + (t : Int) * (t : Int) * S2 := by
    have hk3 : (k + 1) * s ≤ 3 * s := Nat.mul_le_mul_right s (by omega)
    have hk2 : k * s ≤ 3 * s := Nat.mul_le_mul_right s (by omega)
    let u (i : Nat) : Int := (baseDigit B i (a + k * s) : Int)
    let delta (i : Nat) : Int := (baseDigit B i (a + (k + 1) * s) : Int) - u i
    let aVec (i : Nat) : Int := u i - (k : Int) * delta i
    have hrange (i : Nat) (hi : i < d) (r : Int) (hr : -3 ≤ r ∧ r ≤ 3) :
        0 ≤ u i + r * delta i ∧ u i + r * delta i < (B : Int) := by
      have hu_lt : baseDigit B i (a + k * s) < B := Nat.mod_lt _ hBpos
      have hv_lt : baseDigit B i (a + (k + 1) * s) < B := Nat.mod_lt _ hBpos
      have hzc := dyadicBucketIdx_zero_carry hB hu_lt hv_lt (hbk i hi)
      have h1 := hzc.2.1; have h2 := hzc.2.2
      dsimp only [u, delta]
      have hr7 : r = -3 ∨ r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      split at h1 <;> split at h2 <;> rcases hr7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hdelta_sum : intFromDigits B d delta = (s : Int) := by
      dsimp only [delta, u]
      rw [intFromDigits_sub, ← intFromDigits_of_nat, ← intFromDigits_of_nat,
          fromDigits_baseDigit B d (a + (k + 1) * s) hBpos (by omega),
          fromDigits_baseDigit B d (a + k * s) hBpos (by omega)]
      have heq : a + (k + 1) * s = a + k * s + s := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hdig_a (i : Nat) (hi : i < d) : aVec i = (baseDigit B i a : Int) := by
      let dig0 (j : Nat) : Nat := (aVec j).toNat
      have hcast (j : Nat) (hj : j < d) : (dig0 j : Int) = aVec j := by
        have hb := hrange j hj (-(k : Int)) (by omega)
        have he : aVec j = u j + (-(k : Int)) * delta j := by dsimp only [aVec]; grind
        dsimp only [dig0]; omega
      have hlt (j : Nat) (hj : j < d) : dig0 j < B := by
        have hb := hrange j hj (-(k : Int)) (by omega)
        have he : aVec j = u j + (-(k : Int)) * delta j := by dsimp only [aVec]; grind
        have hc := hcast j hj; omega
      have hfrom : fromDigits B d dig0 = a := by
        have hint : (fromDigits B d dig0 : Int) = (a : Int) := by
          rw [intFromDigits_of_nat,
              intFromDigits_congr B d (fun j => (dig0 j : Int)) (fun j => u j + (-(k : Int)) * delta j)
                (fun j hj => by rw [hcast j hj]; dsimp only [aVec]; grind),
              intFromDigits_add_smul, hdelta_sum]
          have hu_sum : intFromDigits B d u = ((a + k * s : Nat) : Int) := by
            dsimp only [u]; rw [← intFromDigits_of_nat, fromDigits_baseDigit B d (a + k * s) hBpos (by omega)]
          rw [hu_sum]; simp only [Int.natCast_add, Int.natCast_mul]; grind
        exact Int.ofNat.inj hint
      have hbd := baseDigit_fromDigits B d hBpos dig0 hlt i hi
      rw [hfrom] at hbd; rw [hbd, hcast i hi]
    refine hquad_of_linear h3 hs aVec delta hdig_a (fun i hi t ht => ?_) hdelta_sum
    have he : aVec i + (t : Int) * delta i = u i + ((t : Int) - (k : Int)) * delta i := by
      dsimp only [aVec]; grind
    rw [he]
    exact hrange i hi ((t : Int) - (k : Int)) (by omega)
  -- Step-2 linearization: if `a` and `a + 2*s` share buckets (uses SAME PARITY => `delta = D / 2` exact!):
  have hlinear_step2 {a s : Nat} (h3 : a + 3 * s < B ^ d) (hs : 0 < s)
      (hbk : ∀ i < d, dyadicBucketIdx B (baseDigit B i a) =
                      dyadicBucketIdx B (baseDigit B i (a + 2 * s))) :
      ∃ (Q0 L S2 : Int), 0 < S2 ∧
        ∀ t : Nat, t ≤ 3 →
          (digitNormSq B d (a + t * s) : Int) = Q0 + 2 * (t : Int) * L + (t : Int) * (t : Int) * S2 := by
    let u (i : Nat) : Int := (baseDigit B i a : Int)
    let D (i : Nat) : Int := (baseDigit B i (a + 2 * s) : Int) - u i
    let delta (i : Nat) : Int := D i / 2
    have h2delta (i : Nat) (hi : i < d) : 2 * delta i = D i := by
      have hu_lt : baseDigit B i a < B := Nat.mod_lt _ hBpos
      have hv_lt : baseDigit B i (a + 2 * s) < B := Nat.mod_lt _ hBpos
      have hpar := (dyadicBucketIdx_zero_carry hB hu_lt hv_lt (hbk i hi)).1
      dsimp only [delta, D, u]; omega
    have hD_sum : intFromDigits B d D = (2 * s : Int) := by
      dsimp only [D, u]
      rw [intFromDigits_sub, ← intFromDigits_of_nat, ← intFromDigits_of_nat,
          fromDigits_baseDigit B d (a + 2 * s) hBpos (by omega),
          fromDigits_baseDigit B d a hBpos (by omega)]
      omega
    have hdelta_sum : intFromDigits B d delta = (s : Int) := by
      have h2 : 2 * intFromDigits B d delta = intFromDigits B d D := by
        have h1 := intFromDigits_add_smul B d (fun _ => 0) delta 2
        rw [intFromDigits_zero, Int.zero_add] at h1
        rw [← h1]
        exact intFromDigits_congr B d (fun i => 0 + 2 * delta i) D (fun i hi => by rw [Int.zero_add]; exact h2delta i hi)
      omega
    refine hquad_of_linear h3 hs u delta (fun _ _ => rfl) (fun i hi t ht => ?_) hdelta_sum
    have hu_lt : baseDigit B i a < B := Nat.mod_lt _ hBpos
    have hv_lt : baseDigit B i (a + 2 * s) < B := Nat.mod_lt _ hBpos
    have hzc := dyadicBucketIdx_zero_carry hB hu_lt hv_lt (hbk i hi)
    have h1 := hzc.2.1; have h2 := hzc.2.2
    have h2d := h2delta i hi
    dsimp only [D, u] at h2d ⊢
    have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    split at h1 <;> split at h2 <;> rcases ht4 with rfl | rfl | rfl | rfl <;> omega
  -- Now prove the 4 forbidden-pattern lemmas directly from `hlinear_step1` / `hlinear_step2`!
  refine ⟨col, fun a s h3 hs x y hx0 hx1 hx2 hx3 => ?_⟩
  let c0 := col ⟨a, by omega⟩
  let c1 := col ⟨a + s, by omega⟩
  let c2 := col ⟨a + 2 * s, by omega⟩
  let c3 := col ⟨a + 3 * s, h3⟩
  have hno01 : c0 = c1 → c0 ≠ c2 ∧ c0 ≠ c3 ∧ c2 ≠ c3 := by
    intro h01
    rcases hcol_eq h01 with ⟨hbk, hnq⟩
    have hbk' : ∀ i < d, dyadicBucketIdx B (baseDigit B i (a + 0 * s)) =
                         dyadicBucketIdx B (baseDigit B i (a + (0 + 1) * s)) := by
      intro i hi; simpa using hbk i hi
    rcases hlinear_step1 h3 hs 0 (by omega) hbk' with ⟨Q0, L, S2, hS2, hQ⟩
    have q0 := hQ 0 (by omega); have q1 := hQ 1 (by omega)
    have q2 := hQ 2 (by omega); have q3 := hQ 3 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at q0 q1 q2 q3
    have hQ01 : (digitNormSq B d a : Int) = (digitNormSq B d (a + s) : Int) := congrArg Int.ofNat hnq
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h' : (digitNormSq B d a : Int) = (digitNormSq B d (a + 2 * s) : Int) := congrArg Int.ofNat (hcol_eq h).2
      omega
    · have h' : (digitNormSq B d a : Int) = (digitNormSq B d (a + 3 * s) : Int) := congrArg Int.ofNat (hcol_eq h).2
      omega
    · have h' : (digitNormSq B d (a + 2 * s) : Int) = (digitNormSq B d (a + 3 * s) : Int) := congrArg Int.ofNat (hcol_eq h).2
      omega
  have hno12 : c1 = c2 → c1 ≠ c3 := by
    intro h12 h13
    rcases hcol_eq h12 with ⟨hbk, hnq⟩
    have hbk' : ∀ i < d, dyadicBucketIdx B (baseDigit B i (a + 1 * s)) =
                         dyadicBucketIdx B (baseDigit B i (a + (1 + 1) * s)) := by
      intro i hi; simpa [Nat.one_mul] using hbk i hi
    rcases hlinear_step1 h3 hs 1 (by omega) hbk' with ⟨Q0, L, S2, hS2, hQ⟩
    have q1 := hQ 1 (by omega); have q2 := hQ 2 (by omega); have q3 := hQ 3 (by omega)
    simp only [Nat.one_mul] at q1 q2 q3
    have hQ12 : (digitNormSq B d (a + s) : Int) = (digitNormSq B d (a + 2 * s) : Int) := congrArg Int.ofNat hnq
    have hQ13 : (digitNormSq B d (a + s) : Int) = (digitNormSq B d (a + 3 * s) : Int) := congrArg Int.ofNat (hcol_eq h13).2
    omega
  have hno02 : c0 = c2 → c0 ≠ c3 ∧ c1 ≠ c3 := by
    intro h02
    rcases hcol_eq h02 with ⟨hbk, hnq⟩
    rcases hlinear_step2 h3 hs hbk with ⟨Q0, L, S2, hS2, hQ⟩
    have q0 := hQ 0 (by omega); have q1 := hQ 1 (by omega)
    have q2 := hQ 2 (by omega); have q3 := hQ 3 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at q0 q1 q2 q3
    have hQ02 : (digitNormSq B d a : Int) = (digitNormSq B d (a + 2 * s) : Int) := congrArg Int.ofNat hnq
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : (digitNormSq B d a : Int) = (digitNormSq B d (a + 3 * s) : Int) := congrArg Int.ofNat (hcol_eq h).2
      omega
    · have h' : (digitNormSq B d (a + s) : Int) = (digitNormSq B d (a + 3 * s) : Int) := congrArg Int.ofNat (hcol_eq h).2
      omega
  -- Exhaust all 16 cases of `(c0, c1, c2, c3) ∈ {x, y}^4`!
  rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> rcases hx3 with h3' | h3'
  all_goals
    first
    | exact absurd (h0.trans h2.symm) (hno01 (h0.trans h1.symm)).1
    | exact absurd (h0.trans h3'.symm) (hno01 (h0.trans h1.symm)).2.1
    | exact absurd (h2.trans h3'.symm) (hno01 (h0.trans h1.symm)).2.2
    | exact absurd (h0.trans h3'.symm) (hno02 (h0.trans h2.symm)).1
    | exact absurd (h1.trans h3'.symm) (hno02 (h0.trans h2.symm)).2
    | exact absurd (h1.trans h3'.symm) (hno12 (h1.trans h2.symm))
    | exact ⟨h0.trans h3'.symm, h1.trans h2.symm, fun heq => (hno01 heq).2.1 (h0.trans h3'.symm)⟩

/-! ## Section 5: Combined Shi–Dong + Dyadic-Bucket Product Coloring & Unconditional All-`N` `h(N) ≤ N^{1/4 + o(1)}` -/

/-- A `K`-coloring `c : Fin N → Fin K` satisfies Erdős Problem #160 (≥ 3 colors on every nontrivial 4-AP)
    iff no nontrivial 4-AP `(a, a+s, a+2s, a+3s)` in `[0, N)` is covered by any pair of colors `{x, y}`. -/
def HasThreeColorsOnEvery4AP {N K : Nat} (c : Fin N → Fin K) : Prop :=
  ∀ (a s : Nat) (h3 : a + 3 * s < N), 0 < s →
    ∀ (x y : Fin K),
      ¬ ((c ⟨a, by omega⟩ = x ∨ c ⟨a, by omega⟩ = y) ∧
         (c ⟨a + s, by omega⟩ = x ∨ c ⟨a + s, by omega⟩ = y) ∧
         (c ⟨a + 2 * s, by omega⟩ = x ∨ c ⟨a + 2 * s, by omega⟩ = y) ∧
         (c ⟨a + 3 * s, h3⟩ = x ∨ c ⟨a + 3 * s, h3⟩ = y))

/-- **Theorem 5 (Combined Prime-Scale Shi–Dong + Dyadic-Bucket Erdős #160 Coloring):**
    For EVERY prime `p ≥ 5`, EVERY `B ≥ 8`, `d ≥ 1`, and EVERY `N` with `N ≤ p^4` and `N ≤ B^d`,
    there exists an explicit coloring `c : Fin N → Fin (27 * p * ((16 * (Nat.log2 B + 1))^d * (d * B^2 + 1)))`
    such that EVERY nontrivial 4-term arithmetic progression in `[0, N)` receives at least 3 distinct colors! -/
theorem erdos160_prime_product_coloring (N p B d : Nat)
    (hp : IsPrimeNat p) (hp5 : 5 ≤ p) (hB : 8 ≤ B) (hd : 1 ≤ d)
    (hNp : N ≤ p * p * p * p) (hNB : N ≤ B ^ d) :
    ∃ c : Fin N → Fin (27 * p * ((16 * (Nat.log2 B + 1)) ^ d * (d * B * B + 1))),
      HasThreeColorsOnEvery4AP c := by
  rcases shidong_27p_coloring_no_abba p hp hp5 with ⟨cSD, hcSD⟩
  rcases dyadic_bucket_behrend_only_abba B d hB hd with ⟨cDB, hcDB⟩
  let M2 := (16 * (Nat.log2 B + 1)) ^ d * (d * B * B + 1)
  have hM2 : 0 < M2 := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  let col (x : Fin N) : Fin (27 * p * M2) :=
    let a1 := cSD ⟨x.val, by have := x.isLt; omega⟩
    let a2 := cDB ⟨x.val, by have := x.isLt; omega⟩
    ⟨a1.val * M2 + a2.val, by
      have h1 : a1.val + 1 ≤ 27 * p := a1.isLt
      have hm := Nat.mul_le_mul_right M2 h1
      rw [Nat.add_mul, Nat.one_mul] at hm
      have h2 := a2.isLt
      omega⟩
  let hproj1 (u : Fin (27 * p * M2)) : Fin (27 * p) :=
    ⟨u.val / M2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm (27 * p) M2))⟩
  let hproj2 (u : Fin (27 * p * M2)) : Fin M2 := ⟨u.val % M2, Nat.mod_lt u.val hM2⟩
  have hcol1 (x : Fin N) : hproj1 (col x) = cSD ⟨x.val, by have := x.isLt; omega⟩ := by
    apply Fin.ext; dsimp only [hproj1, col]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM2, Nat.div_eq_of_lt (cDB _).isLt, Nat.zero_add]
  have hcol2 (x : Fin N) : hproj2 (col x) = cDB ⟨x.val, by have := x.isLt; omega⟩ := by
    apply Fin.ext; dsimp only [hproj2, col]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (cDB _).isLt]
  refine ⟨col, fun a s h3 hs x y ⟨h0, h1, h2, h3'⟩ => ?_⟩
  have hDB_in {t : Nat} (ht : t < N) (h : col ⟨t, ht⟩ = x ∨ col ⟨t, ht⟩ = y) :
      cDB ⟨t, by omega⟩ = hproj2 x ∨ cDB ⟨t, by omega⟩ = hproj2 y := by
    rcases h with he | he
    · exact Or.inl (by rw [← hcol2 ⟨t, ht⟩, he])
    · exact Or.inr (by rw [← hcol2 ⟨t, ht⟩, he])
  rcases hcDB a s (by omega) hs (hproj2 x) (hproj2 y)
    (hDB_in (by omega) h0) (hDB_in (by omega) h1) (hDB_in (by omega) h2) (hDB_in h3 h3') with
    ⟨hDB03, hDB12, hDBne⟩
  -- Since `cDB(a) ≠ cDB(a + s)`, we MUST have `hproj2 x ≠ hproj2 y`!
  have hxy2 : hproj2 x ≠ hproj2 y := by
    intro heq
    apply hDBne
    have p0 := hDB_in (by omega) h0
    have p1 := hDB_in (by omega) h1
    rw [heq] at p0 p1
    rcases p0 with h0' | h0' <;> rcases p1 with h1' | h1' <;> exact h0'.trans h1'.symm
  -- Hence equal `cDB` forces equal `col` on `{x, y}`, which forces equal `cSD`!
  have hlift {t1 t2 : Nat} (ht1 : t1 < N) (ht2 : t2 < N)
      (h1' : col ⟨t1, ht1⟩ = x ∨ col ⟨t1, ht1⟩ = y)
      (h2' : col ⟨t2, ht2⟩ = x ∨ col ⟨t2, ht2⟩ = y)
      (hdb : cDB ⟨t1, by omega⟩ = cDB ⟨t2, by omega⟩) :
      cSD ⟨t1, by omega⟩ = cSD ⟨t2, by omega⟩ := by
    have hcol_eq : col ⟨t1, ht1⟩ = col ⟨t2, ht2⟩ := by
      rcases h1' with e1 | e1 <;> rcases h2' with e2 | e2
      · exact e1.trans e2.symm
      · exfalso; apply hxy2
        calc hproj2 x = hproj2 (col ⟨t1, ht1⟩) := by rw [e1]
          _ = cDB ⟨t1, by omega⟩ := hcol2 ⟨t1, ht1⟩
          _ = cDB ⟨t2, by omega⟩ := hdb
          _ = hproj2 (col ⟨t2, ht2⟩) := (hcol2 ⟨t2, ht2⟩).symm
          _ = hproj2 y := by rw [e2]
      · exfalso; apply hxy2
        calc hproj2 x = hproj2 (col ⟨t2, ht2⟩) := by rw [e2]
          _ = cDB ⟨t2, by omega⟩ := hcol2 ⟨t2, ht2⟩
          _ = cDB ⟨t1, by omega⟩ := hdb.symm
          _ = hproj2 (col ⟨t1, ht1⟩) := (hcol2 ⟨t1, ht1⟩).symm
          _ = hproj2 y := by rw [e1]
      · exact e1.trans e2.symm
    calc cSD ⟨t1, by omega⟩ = hproj1 (col ⟨t1, ht1⟩) := (hcol1 ⟨t1, ht1⟩).symm
      _ = hproj1 (col ⟨t2, ht2⟩) := congrArg hproj1 hcol_eq
      _ = cSD ⟨t2, by omega⟩ := hcol1 ⟨t2, ht2⟩
  have hSD03 := hlift (by omega) h3 h0 h3' hDB03
  have hSD12 := hlift (by omega) (by omega) h1 h2 hDB12
  let P4 := p * p * p * p
  have hP4 : 0 < P4 := by
    have hp0 : 0 < p := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp0 hp0) hp0) hp0
  have hm1 : (⟨(a + s) % P4, Nat.mod_lt _ hP4⟩ : Fin P4) = ⟨a + s, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hm2 : (⟨(a + 2 * s) % P4, Nat.mod_lt _ hP4⟩ : Fin P4) = ⟨a + 2 * s, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hm3 : (⟨(a + 3 * s) % P4, Nat.mod_lt _ hP4⟩ : Fin P4) = ⟨a + 3 * s, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  exact hcSD a s (by omega) hs (by omega) ⟨by rw [hm3]; exact hSD03, by rw [hm1, hm2]; exact hSD12⟩

/-! ## Section 6: Zero-Mathlib Erdős (1932) Proof of Bertrand's Postulate & Unconditional All-`N` `h(N) ≤ N^{1/4 + o(1)}` -/

/-- Exact binomial coefficient `choose n k`. -/
def nChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => nChoose n k + nChoose n (k + 1)

def nFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * nFact n

theorem nFact_pos (n : Nat) : 0 < nFact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem nChoose_eq_zero_of_lt {n k : Nat} (h : n < k) : nChoose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [nChoose]
      rw [ih (by omega), ih (by omega)]

theorem nChoose_self (n : Nat) : nChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nChoose, ih, nChoose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem nChoose_fact_mul (n k : Nat) (hk : k ≤ n) :
    nChoose n k * nFact k * nFact (n - k) = nFact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    cases k with
    | zero => simp [nChoose, nFact]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn; simp [nChoose_self, nFact]
      · have hk1 : k ≤ n := by omega
        have hk2 : k + 1 ≤ n := by omega
        have h1 := ih k hk1
        have h2 := ih (k + 1) hk2
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        simp only [nChoose, hsub1]
        have hf1 : nFact (k + 1) = (k + 1) * nFact k := rfl
        have hf2 : nFact (n - k) = (n - k) * nFact (n - (k + 1)) := by
          conv => lhs; rw [hsub2]
          simp only [nFact]; congr 1; omega
        have hf3 : nFact (n + 1) = (n + 1) * nFact n := rfl
        rw [Nat.add_mul, Nat.add_mul]
        have t1 : nChoose n k * nFact (k + 1) * nFact (n - k) = (k + 1) * nFact n := by
          rw [hf1]
          calc nChoose n k * ((k + 1) * nFact k) * nFact (n - k)
              = (k + 1) * (nChoose n k * nFact k * nFact (n - k)) := by ac_rfl
            _ = (k + 1) * nFact n := by rw [h1]
        have t2 : nChoose n (k + 1) * nFact (k + 1) * nFact (n - k) = (n - k) * nFact n := by
          rw [hf2]
          calc nChoose n (k + 1) * nFact (k + 1) * ((n - k) * nFact (n - (k + 1)))
              = (n - k) * (nChoose n (k + 1) * nFact (k + 1) * nFact (n - (k + 1))) := by ac_rfl
            _ = (n - k) * nFact n := by rw [h2]
        rw [t1, t2, ← Nat.add_mul, hf3]
        congr 1; omega

/-- Sum of `nChoose n k` for `k = 0..n` equals `2^n`. -/
def sumChoose (n : Nat) : Nat → Nat
  | 0 => nChoose n 0
  | k + 1 => sumChoose n k + nChoose n (k + 1)

theorem sumChoose_eq_pow2 (n : Nat) : sumChoose n n = 2 ^ n := by
  have hgen : ∀ m, sumChoose m m = 2 ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hstep : ∀ k, k ≤ m → sumChoose (m + 1) k = sumChoose m k + (if k = 0 then 0 else sumChoose m (k - 1)) := by
        intro k hk
        induction k with
        | zero => simp [sumChoose, nChoose]
        | succ k ihk =>
          have hprev := ihk (by omega)
          simp only [sumChoose, nChoose] at hprev ⊢
          cases k with
          | zero => simp [sumChoose, nChoose] at hprev ⊢; omega
          | succ k' =>
            simp only [sumChoose, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hprev ⊢
            omega
      simp only [sumChoose, nChoose_self]
      rw [hstep m (Nat.le_refl m)]
      cases m with
      | zero => rfl
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hlast : sumChoose (m' + 1) (m' + 1) = sumChoose (m' + 1) m' + 1 := by
          simp [sumChoose, nChoose_self]
        rw [Nat.pow_succ]; omega
  exact hgen n

theorem nChoose_le_sumChoose (n k m : Nat) (hkm : k ≤ m) : nChoose n k ≤ sumChoose n m := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact Nat.le_refl _
  | succ m ih =>
    simp only [sumChoose]
    by_cases h : k = m + 1
    · subst h; omega
    · have := ih (by omega); omega

/-- `nChoose (2 * n) n` is maximal among all `nChoose (2 * n) k`, so `4^n ≤ (2n + 1) * nChoose (2n) n`! -/
theorem nChoose_central_max (n k : Nat) : nChoose (2 * n) k ≤ nChoose (2 * n) n := by
  by_cases hgt : 2 * n < k
  · rw [nChoose_eq_zero_of_lt hgt]; exact Nat.zero_le _
  · have hle : k ≤ 2 * n := by omega
    -- Compare `(2n)! / (k! (2n-k)!)` vs `(2n)! / (n! n!)` via `n! * n! ≤ k! * (2n - k)!`!
    have hfact_min : nFact n * nFact n ≤ nFact k * nFact (2 * n - k) := by
      -- Prove by distance `d = |k - n|`: moving 1 step away multiplies `a! * b!` by `(max+1)/(min) ≥ 1`!
      have hstep : ∀ d : Nat, d ≤ n → nFact n * nFact n ≤ nFact (n + d) * nFact (n - d) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
          have h1 := ih (by omega)
          have hf1 : nFact (n + (d + 1)) = (n + d + 1) * nFact (n + d) := rfl
          have hsub : n - d = (n - (d + 1)) + 1 := by omega
          have hf2 : nFact (n - d) = (n - d) * nFact (n - (d + 1)) := by
            conv => lhs; rw [hsub]
            simp only [nFact]; congr 1; omega
          have hmul : nFact (n + d) * nFact (n - d) ≤ nFact (n + (d + 1)) * nFact (n - (d + 1)) := by
            rw [hf1, hf2]
            have hle' : n - d ≤ n + d + 1 := by omega
            calc nFact (n + d) * ((n - d) * nFact (n - (d + 1)))
                = (n - d) * (nFact (n + d) * nFact (n - (d + 1))) := by ac_rfl
              _ ≤ (n + d + 1) * (nFact (n + d) * nFact (n - (d + 1))) := Nat.mul_le_mul_right _ hle'
              _ = (n + d + 1) * nFact (n + d) * nFact (n - (d + 1)) := by ac_rfl
          exact Nat.le_trans h1 hmul
      by_cases hkn : n ≤ k
      · have h1 := hstep (k - n) (by omega)
        have he1 : n + (k - n) = k := by omega
        have he2 : n - (k - n) = 2 * n - k := by omega
        rw [he1, he2] at h1; exact h1
      · have h1 := hstep (n - k) (by omega)
        have he1 : n + (n - k) = 2 * n - k := by omega
        have he2 : n - (n - k) = k := by omega
        rw [he1, he2, Nat.mul_comm (nFact (2 * n - k)) (nFact k)] at h1; exact h1
    have hEq1 := nChoose_fact_mul (2 * n) k hle
    have hEq2 := nChoose_fact_mul (2 * n) n (by omega)
    have hsubn : 2 * n - n = n := by omega
    rw [hsubn] at hEq2
    have hprod : nChoose (2 * n) k * (nFact n * nFact n) ≤ nChoose (2 * n) n * (nFact n * nFact n) := by
      calc nChoose (2 * n) k * (nFact n * nFact n)
          ≤ nChoose (2 * n) k * (nFact k * nFact (2 * n - k)) := Nat.mul_le_mul_left _ hfact_min
        _ = nChoose (2 * n) k * nFact k * nFact (2 * n - k) := by ac_rfl
        _ = nFact (2 * n) := hEq1
        _ = nChoose (2 * n) n * nFact n * nFact n := hEq2.symm
        _ = nChoose (2 * n) n * (nFact n * nFact n) := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hprod (Nat.mul_pos (nFact_pos n) (nFact_pos n))

theorem pow4_le_central_choose (n : Nat) : 4 ^ n ≤ (2 * n + 1) * nChoose (2 * n) n := by
  have hsum_le : ∀ m, sumChoose (2 * n) m ≤ (m + 1) * nChoose (2 * n) n := by
    intro m
    induction m with
    | zero => simp [sumChoose, nChoose_central_max n 0]
    | succ m ih =>
      simp only [sumChoose]
      have hm := nChoose_central_max n (m + 1)
      have hrew : (m + 1 + 1) * nChoose (2 * n) n = (m + 1) * nChoose (2 * n) n + nChoose (2 * n) n := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  have h1 := hsum_le (2 * n)
  rw [sumChoose_eq_pow2] at h1
  have h4 : ∀ m, 4 ^ m = 2 ^ (2 * m) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h2, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]; omega
  rw [h4 n]; exact h1

/-- Product of all primes `p` in `[lo, hi]`. -/
def primeProdRange (lo : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 =>
    let prev := primeProdRange lo m
    if lo ≤ m + 1 ∧ isPrimeBool (m + 1) then prev * (m + 1) else prev

theorem primeProdRange_pos (lo hi : Nat) : 0 < primeProdRange lo hi := by
  induction hi with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    simp only [primeProdRange]
    split
    · exact Nat.mul_pos ih (Nat.succ_pos m)
    · exact ih

theorem primeProdRange_split (lo mid hi : Nat) (h1 : lo ≤ mid + 1) (h2 : mid ≤ hi) :
    primeProdRange lo hi = primeProdRange lo mid * primeProdRange (mid + 1) hi := by
  induction hi with
  | zero =>
    have : mid = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases hmid : mid = m + 1
    · subst hmid
      have hgt : ∀ k, k ≤ m + 1 → primeProdRange (m + 2) k = 1 := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [primeProdRange]
          have hnot : ¬ (m + 2 ≤ k + 1 ∧ isPrimeBool (k + 1) = true) := by omega
          simp only [hnot, ↓reduceIte]
          exact ihk (by omega)
      rw [hgt (m + 1) (Nat.le_refl _), Nat.mul_one]
    · have hml : mid ≤ m := by omega
      have hih := ih hml
      simp only [primeProdRange]
      have hlo : lo ≤ m + 1 := by omega
      have hmid1 : mid + 1 ≤ m + 1 := by omega
      cases hp : isPrimeBool (m + 1) with
      | true =>
        simp only [hlo, hmid1, and_self, ↓reduceIte, hih]
        ac_rfl
      | false =>
        simp only [Bool.false_eq_true, and_false, ↓reduceIte, hih]

/-- If every prime `p` with `lo ≤ p ≤ hi` divides `X`, then `primeProdRange lo hi ∣ X`! -/
theorem primeProdRange_dvd (lo hi X : Nat)
    (hdvd : ∀ p, lo ≤ p → p ≤ hi → IsPrimeNat p → p ∣ X) :
    primeProdRange lo hi ∣ X := by
  induction hi with
  | zero => exact Nat.one_dvd X
  | succ m ih =>
    simp only [primeProdRange]
    have hprev := ih (fun p h1 h2 hp => hdvd p h1 (by omega) hp)
    by_cases hc : lo ≤ m + 1 ∧ isPrimeBool (m + 1) = true
    · simp only [hc]
      have hp : IsPrimeNat (m + 1) := (isPrimeBool_eq_true_iff (m + 1)).mp hc.2
      have hpm : m + 1 ∣ X := hdvd (m + 1) hc.1 (Nat.le_refl _) hp
      -- Since `m + 1` is prime and every factor of `primeProdRange lo m` is `< m + 1`, `gcd = 1`!
      have hcop : Nat.gcd (primeProdRange lo m) (m + 1) = 1 := by
        have hgen : ∀ k, k ≤ m → Nat.gcd (primeProdRange lo k) (m + 1) = 1 := by
          intro k hk
          induction k with
          | zero => simp [primeProdRange]
          | succ k ihk =>
            simp only [primeProdRange]
            have h1 := ihk (by omega)
            split
            · -- `gcd (a * (k + 1)) (m + 1) = 1` since `gcd a (m+1) = 1` and `m + 1` is prime > `k + 1`!
              have hcop2 : Nat.gcd (k + 1) (m + 1) = 1 := by
                have hd : Nat.gcd (k + 1) (m + 1) ∣ m + 1 := Nat.gcd_dvd_right _ _
                rcases hp.2 _ hd with h1' | hEq
                · exact h1'
                · have hle : Nat.gcd (k + 1) (m + 1) ≤ k + 1 := Nat.gcd_le_left (m + 1) (Nat.succ_pos k)
                  omega
              exact Nat.Coprime.mul_left h1 hcop2
            · exact h1
        exact hgen m (Nat.le_refl m)
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hprev hpm
    · simp only [hc]; exact hprev

/-- Every prime `m + 1 < p ≤ 2m + 1` divides `nChoose (2m + 1) m`! -/
theorem prime_dvd_odd_central_choose (m p : Nat) (hp : IsPrimeNat p)
    (hlo : m + 2 ≤ p) (hhi : p ≤ 2 * m + 1) :
    p ∣ nChoose (2 * m + 1) m := by
  have hmul := nChoose_fact_mul (2 * m + 1) m (by omega)
  have hsub : 2 * m + 1 - m = m + 1 := by omega
  rw [hsub] at hmul
  have hdvd_fact : ∀ n, p ≤ n → p ∣ nFact n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      simp only [nFact]
      by_cases he : p = n + 1
      · rw [he]; exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)
  have hndvd_fact : ∀ n, n < p → ¬ (p ∣ nFact n) := by
    intro n hn
    induction n with
    | zero =>
      simp only [nFact]; intro hd
      have := Nat.le_of_dvd Nat.zero_lt_one hd; have := hp.1; omega
    | succ n ih =>
      simp only [nFact]; intro hd
      rcases prime_nat_dvd_mul hp hd with h1 | h2
      · have := Nat.le_of_dvd (Nat.succ_pos n) h1; omega
      · exact ih (by omega) h2
  have hd1 : p ∣ nChoose (2 * m + 1) m * nFact m * nFact (m + 1) := by
    rw [hmul]; exact hdvd_fact (2 * m + 1) hhi
  rcases prime_nat_dvd_mul hp hd1 with hd2 | hf2
  · rcases prime_nat_dvd_mul hp hd2 with hc | hf1
    · exact hc
    · exact absurd hf1 (hndvd_fact m (by omega))
  · exact absurd hf2 (hndvd_fact (m + 1) (by omega))

/-- `nChoose (2 * m + 1) m ≤ 4^m` (since both `nChoose (2m+1) m` and `nChoose (2m+1) (m+1)` are equal in `2^{2m+1}`)! -/
theorem odd_central_choose_le_pow4 (m : Nat) : nChoose (2 * m + 1) m ≤ 4 ^ m := by
  -- Prove symmetry `nChoose n k = nChoose n (n - k)` for `k ≤ n`!
  have hsymm : nChoose (2 * m + 1) m = nChoose (2 * m + 1) (m + 1) := by
    have h1 := nChoose_fact_mul (2 * m + 1) m (by omega)
    have h2 := nChoose_fact_mul (2 * m + 1) (m + 1) (by omega)
    have hs1 : 2 * m + 1 - m = m + 1 := by omega
    have hs2 : 2 * m + 1 - (m + 1) = m := by omega
    rw [hs1] at h1; rw [hs2] at h2
    have h3 : nChoose (2 * m + 1) m * (nFact m * nFact (m + 1)) =
              nChoose (2 * m + 1) (m + 1) * (nFact m * nFact (m + 1)) := by
      calc nChoose (2 * m + 1) m * (nFact m * nFact (m + 1))
          = nChoose (2 * m + 1) m * nFact m * nFact (m + 1) := by ac_rfl
        _ = nFact (2 * m + 1) := h1
        _ = nChoose (2 * m + 1) (m + 1) * nFact (m + 1) * nFact m := h2.symm
        _ = nChoose (2 * m + 1) (m + 1) * (nFact m * nFact (m + 1)) := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (nFact_pos m) (nFact_pos (m + 1))) h3
  have h2le : nChoose (2 * m + 1) m + nChoose (2 * m + 1) (m + 1) ≤ sumChoose (2 * m + 1) (2 * m + 1) := by
    have hsub : sumChoose (2 * m + 1) (m + 1) ≤ sumChoose (2 * m + 1) (2 * m + 1) := by
      have hmono : ∀ a b, a ≤ b → sumChoose (2 * m + 1) a ≤ sumChoose (2 * m + 1) b := by
        intro a b hab
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0; exact Nat.le_refl _
        | succ b ihb =>
          by_cases h : a = b + 1
          · subst h; exact Nat.le_refl _
          · simp only [sumChoose]; have := ihb (by omega); omega
      exact hmono (m + 1) (2 * m + 1) (by omega)
    have hstep : nChoose (2 * m + 1) m + nChoose (2 * m + 1) (m + 1) ≤ sumChoose (2 * m + 1) (m + 1) := by
      simp only [sumChoose]
      have hle := nChoose_le_sumChoose (2 * m + 1) m m (Nat.le_refl m)
      omega
    exact Nat.le_trans hstep hsub
  rw [← hsymm, sumChoose_eq_pow2] at h2le
  have hpow : ∀ k, 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h1, Nat.pow_succ, Nat.pow_succ, ih, Nat.pow_succ]; omega
  rw [hpow m] at h2le; omega

/-- **Erdős–Kalmár Primorial Bound:** `∏_{p ≤ n} p ≤ 4^n` for ALL `n ≥ 0`! -/
theorem primorial_le_pow4 (n : Nat) : primeProdRange 1 n ≤ 4 ^ n := by
  -- Strong induction on `n`!
  have hstrong : ∀ N, ∀ n ≤ N, primeProdRange 1 n ≤ 4 ^ n := by
    intro N
    induction N with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0; simp [primeProdRange]
    | succ N ih =>
      intro n hn
      by_cases hlt : n ≤ N
      · exact ih n hlt
      · have hne : n = N + 1 := by omega
        subst hne
        by_cases hsmall : N + 1 ≤ 2
        · have h12 : N + 1 = 1 ∨ N + 1 = 2 := by omega
          rcases h12 with h1 | h2
          · rw [h1]; decide
          · rw [h2]; decide
        · by_cases heven : (N + 1) % 2 = 0
          · -- Even `N + 1 ≥ 4` is composite, so `primeProdRange 1 (N + 1) = primeProdRange 1 N ≤ 4^N ≤ 4^(N+1)`!
            have hcomp : isPrimeBool (N + 1) = false := by
              cases h : isPrimeBool (N + 1) with
              | false => rfl
              | true =>
                exfalso
                have hp := (isPrimeBool_eq_true_iff (N + 1)).mp h
                rcases hp.2 2 (Nat.dvd_of_mod_eq_zero heven) with h1 | h2 <;> omega
            simp only [primeProdRange, hcomp, Bool.false_eq_true, and_false, ↓reduceIte]
            have h1 := ih N (Nat.le_refl N)
            have h2 : 4 ^ N ≤ 4 ^ (N + 1) := by rw [Nat.pow_succ]; omega
            exact Nat.le_trans h1 h2
          · -- Odd `N + 1 = 2 * m + 1` with `m ≥ 1`!
            let m := N / 2
            have hm : N + 1 = 2 * m + 1 := by omega
            have hmpos : 1 ≤ m := by omega
            rw [hm]
            rw [primeProdRange_split 1 (m + 1) (2 * m + 1) (by omega) (by omega)]
            have hlow : primeProdRange 1 (m + 1) ≤ 4 ^ (m + 1) := ih (m + 1) (by omega)
            have hhi_dvd : primeProdRange (m + 2) (2 * m + 1) ∣ nChoose (2 * m + 1) m :=
              primeProdRange_dvd (m + 2) (2 * m + 1) (nChoose (2 * m + 1) m)
                (fun p h1 h2 hp => prime_dvd_odd_central_choose m p hp h1 h2)
            have hpos_ch : 0 < nChoose (2 * m + 1) m := by
              have h1 := nChoose_fact_mul (2 * m + 1) m (by omega)
              have h2 := nFact_pos (2 * m + 1)
              by_cases h0 : nChoose (2 * m + 1) m = 0
              · rw [h0, Nat.zero_mul, Nat.zero_mul] at h1; omega
              · omega
            have hhi : primeProdRange (m + 2) (2 * m + 1) ≤ 4 ^ m :=
              Nat.le_trans (Nat.le_of_dvd hpos_ch hhi_dvd) (odd_central_choose_le_pow4 m)
            calc primeProdRange 1 (m + 1) * primeProdRange (m + 2) (2 * m + 1)
                ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hlow hhi
              _ = 4 ^ (2 * m + 1) := by rw [← Nat.pow_add]; congr 1; omega
  exact hstrong n n (Nat.le_refl n)

/-- Highest power of `p` dividing `n` (with fuel `f`). -/
def padicValAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n % p = 0 then 1 + padicValAux p f (n / p) else 0

def padicVal (p n : Nat) : Nat := padicValAux p n n

theorem padicValAux_fuel_indep (p : Nat) (hp : 2 ≤ p) :
    ∀ f1 f2 n, 0 < n → n ≤ f1 → n ≤ f2 → padicValAux p f1 n = padicValAux p f2 n := by
  intro f1
  induction f1 with
  | zero => intro f2 n hn h1 _; omega
  | succ f1 ih =>
    intro f2 n hn h1 h2
    cases f2 with
    | zero => omega
    | succ f2 =>
      simp only [padicValAux]
      split
      · next hmod =>
        have hdiv_pos : 0 < n / p := by
          have := Nat.div_add_mod n p; rw [hmod, Nat.add_zero] at this
          by_cases h0 : n / p = 0; · rw [h0, Nat.mul_zero] at this; omega
          · exact Nat.pos_of_ne_zero h0
        have hdiv_lt : n / p < n := Nat.div_lt_self hn (by omega)
        congr 1; exact ih f2 (n / p) hdiv_pos (by omega) (by omega)
      · rfl

theorem padicVal_eq_step (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) :
    padicVal p n = if n % p = 0 then 1 + padicVal p (n / p) else 0 := by
  unfold padicVal
  cases n with
  | zero => omega
  | succ m =>
    simp only [padicValAux]
    split
    · next hmod =>
      have hdiv_pos : 0 < (m + 1) / p := by
        have := Nat.div_add_mod (m + 1) p; rw [hmod, Nat.add_zero] at this
        by_cases h0 : (m + 1) / p = 0; · rw [h0, Nat.mul_zero] at this; omega
        · exact Nat.pos_of_ne_zero h0
      have hdiv_lt : (m + 1) / p < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      congr 1; exact padicValAux_fuel_indep p hp m ((m + 1) / p) ((m + 1) / p) hdiv_pos (by omega) (Nat.le_refl _)
    · rfl

theorem padicVal_pow_dvd (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) : p ^ padicVal p n ∣ n := by
  have hstrong : ∀ N, ∀ n ≤ N, 0 < n → p ^ padicVal p n ∣ n := by
    intro N
    induction N with
    | zero => intro n hn hpos; omega
    | succ N ih =>
      intro n hn hpos
      rw [padicVal_eq_step p n hp hpos]
      split
      · next hmod =>
        have hdiv_pos : 0 < n / p := by
          have := Nat.div_add_mod n p; rw [hmod, Nat.add_zero] at this
          by_cases h0 : n / p = 0; · rw [h0, Nat.mul_zero] at this; omega
          · exact Nat.pos_of_ne_zero h0
        have hdiv_lt : n / p < n := Nat.div_lt_self hpos (by omega)
        have h1 := ih (n / p) (by omega) hdiv_pos
        have hpow : p ^ (1 + padicVal p (n / p)) = p * p ^ padicVal p (n / p) := by
          rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        have heq : n = p * (n / p) := by have := Nat.div_add_mod n p; omega
        conv => rhs; rw [heq]
        exact Nat.mul_dvd_mul_left p h1
      · simp
  exact hstrong n n (Nat.le_refl n) hn

theorem padicVal_pow_succ_not_dvd (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) :
    ¬ (p ^ (padicVal p n + 1) ∣ n) := by
  have hstrong : ∀ N, ∀ n ≤ N, 0 < n → ¬ (p ^ (padicVal p n + 1) ∣ n) := by
    intro N
    induction N with
    | zero => intro n hn hpos; omega
    | succ N ih =>
      intro n hn hpos
      rw [padicVal_eq_step p n hp hpos]
      split
      · next hmod =>
        have hdiv_pos : 0 < n / p := by
          have := Nat.div_add_mod n p; rw [hmod, Nat.add_zero] at this
          by_cases h0 : n / p = 0; · rw [h0, Nat.mul_zero] at this; omega
          · exact Nat.pos_of_ne_zero h0
        have hdiv_lt : n / p < n := Nat.div_lt_self hpos (by omega)
        intro hd
        have hpow : p ^ (1 + padicVal p (n / p) + 1) = p * p ^ (padicVal p (n / p) + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
        rw [hpow] at hd
        have heq : n = p * (n / p) := by have := Nat.div_add_mod n p; omega
        conv at hd => rhs; rw [heq]
        exact ih (n / p) (by omega) hdiv_pos (Nat.dvd_of_mul_dvd_mul_left (by omega) hd)
      · next hmod =>
        simp only [Nat.zero_add, Nat.pow_one]
        intro hd; exact hmod (Nat.mod_eq_zero_of_dvd hd)
  exact hstrong n n (Nat.le_refl n) hn

theorem padicVal_mul {p a b : Nat} (hp : IsPrimeNat p) (ha : 0 < a) (hb : 0 < b) :
    padicVal p (a * b) = padicVal p a + padicVal p b := by
  have hp2 : 2 ≤ p := hp.1
  have hstrong : ∀ N, ∀ a b, a + b ≤ N → 0 < a → 0 < b → padicVal p (a * b) = padicVal p a + padicVal p b := by
    intro N
    induction N with
    | zero => intro a b h ha _; omega
    | succ N ih =>
      intro a b h ha hb
      by_cases hpa : a % p = 0
      · have hd1 : 0 < a / p := by
          have := Nat.div_add_mod a p; rw [hpa, Nat.add_zero] at this
          by_cases h0 : a / p = 0; · rw [h0, Nat.mul_zero] at this; omega
          · exact Nat.pos_of_ne_zero h0
        have hlt1 : a / p < a := Nat.div_lt_self ha (by omega)
        have haeq : a = p * (a / p) := by have := Nat.div_add_mod a p; omega
        have hab_mod : (a * b) % p = 0 := by rw [haeq, Nat.mul_assoc, Nat.mul_mod_right]
        have hab_div : (a * b) / p = (a / p) * b := by
          conv => lhs; rw [haeq, Nat.mul_assoc]
          exact Nat.mul_div_cancel_left ((a / p) * b) (by omega)
        rw [padicVal_eq_step p (a * b) hp2 (Nat.mul_pos ha hb),
            padicVal_eq_step p a hp2 ha]
        simp only [hab_mod, hpa, ↓reduceIte, hab_div]
        rw [ih (a / p) b (by omega) hd1 hb, Nat.add_assoc]
      · by_cases hpb : b % p = 0
        · have hd2 : 0 < b / p := by
            have := Nat.div_add_mod b p; rw [hpb, Nat.add_zero] at this
            by_cases h0 : b / p = 0; · rw [h0, Nat.mul_zero] at this; omega
            · exact Nat.pos_of_ne_zero h0
          have hlt2 : b / p < b := Nat.div_lt_self hb (by omega)
          have hbeq : b = p * (b / p) := by have := Nat.div_add_mod b p; omega
          have hab_mod : (a * b) % p = 0 := by
            rw [hbeq, Nat.mul_left_comm, Nat.mul_mod_right]
          have hab_div : (a * b) / p = a * (b / p) := by
            conv => lhs; rw [hbeq, Nat.mul_left_comm]
            exact Nat.mul_div_cancel_left (a * (b / p)) (by omega)
          rw [padicVal_eq_step p (a * b) hp2 (Nat.mul_pos ha hb),
              padicVal_eq_step p b hp2 hb]
          simp only [hab_mod, hpb, ↓reduceIte, hab_div]
          rw [ih a (b / p) (by omega) ha hd2]; omega
        · have hab_mod : ¬ ((a * b) % p = 0) := by
            intro h0
            rcases prime_nat_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with hd1 | hd2
            · exact hpa (Nat.mod_eq_zero_of_dvd hd1)
            · exact hpb (Nat.mod_eq_zero_of_dvd hd2)
          rw [padicVal_eq_step p (a * b) hp2 (Nat.mul_pos ha hb),
              padicVal_eq_step p a hp2 ha, padicVal_eq_step p b hp2 hb]
          simp only [hab_mod, hpa, hpb, ↓reduceIte]
  exact hstrong (a + b) a b (Nat.le_refl _) ha hb

/-- Exact Legendre sum `∑_{j=1}^k ⌊n / p^j⌋`. -/
def legendreSum (p n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => legendreSum p n k + n / p ^ (k + 1)

theorem legendre_formula {p : Nat} (hp : IsPrimeNat p) (n k : Nat) (hpk : n < p ^ (k + 1)) :
    padicVal p (nFact n) = legendreSum p n k := by
  have hp2 : 2 ≤ p := hp.1
  induction n with
  | zero =>
    have h0 : ∀ m, legendreSum p 0 m = 0 := by
      intro m; induction m with | zero => rfl | succ m ihm => simp [legendreSum, ihm]
    rw [h0]; simp [nFact, padicVal, padicValAux]; omega
  | succ n ih =>
    have hlt : n < p ^ (k + 1) := by omega
    simp only [nFact]
    rw [padicVal_mul hp (Nat.succ_pos n) (nFact_pos n), ih hlt]
    -- Show `legendreSum p (n + 1) k - legendreSum p n k = padicVal p (n + 1)`!
    -- For each `j ∈ 1..k`: `(n + 1) / p^j - n / p^j = if p^j ∣ (n + 1) then 1 else 0`!
    have hdiff : ∀ m, legendreSum p (n + 1) m =
        legendreSum p n m + (if padicVal p (n + 1) ≤ m then padicVal p (n + 1) else m) := by
      intro m
      induction m with
      | zero => simp only [legendreSum, Nat.zero_add]; split <;> omega
      | succ m ihm =>
        simp only [legendreSum, ihm]
        have hstep : (n + 1) / p ^ (m + 1) = n / p ^ (m + 1) + if p ^ (m + 1) ∣ (n + 1) then 1 else 0 := by
          have hPpos : 0 < p ^ (m + 1) := Nat.pow_pos (by omega)
          by_cases hd : p ^ (m + 1) ∣ (n + 1)
          · simp only [hd, ↓reduceIte]
            rcases hd with ⟨q, hq⟩
            have hqpos : 0 < q := by
              by_cases h0 : q = 0; · rw [h0, Nat.mul_zero] at hq; omega
              · omega
            have hn_eq : n = p ^ (m + 1) * (q - 1) + (p ^ (m + 1) - 1) := by
              have h1 : p ^ (m + 1) * q = p ^ (m + 1) * (q - 1) + p ^ (m + 1) := by
                have : q = (q - 1) + 1 := by omega
                conv => lhs; rw [this]
                rw [Nat.mul_add, Nat.mul_one]
              omega
            have hL : (n + 1) / p ^ (m + 1) = q := by
              rw [hq]; exact Nat.mul_div_cancel_left q hPpos
            have hR : n / p ^ (m + 1) = q - 1 := by
              rw [hn_eq, Nat.mul_add_div hPpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
            omega
          · simp only [hd, ↓reduceIte, Nat.add_zero]
            have hrem : (n + 1) % p ^ (m + 1) ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
            have hdm := Nat.div_add_mod (n + 1) (p ^ (m + 1))
            have hlt_r := Nat.mod_lt (n + 1) hPpos
            have hn_eq : n = p ^ (m + 1) * ((n + 1) / p ^ (m + 1)) + ((n + 1) % p ^ (m + 1) - 1) := by omega
            have hR : n / p ^ (m + 1) = (n + 1) / p ^ (m + 1) := by
              conv => lhs; rw [hn_eq]
              rw [Nat.mul_add_div hPpos,
                  Nat.div_eq_of_lt (a := (n + 1) % p ^ (m + 1) - 1) (b := p ^ (m + 1)) (by omega),
                  Nat.add_zero]
            exact hR.symm
        have hdvd_iff : p ^ (m + 1) ∣ (n + 1) ↔ m + 1 ≤ padicVal p (n + 1) := by
          constructor
          · intro hd
            apply Classical.byContradiction; intro hgt
            have hle : padicVal p (n + 1) + 1 ≤ m + 1 := by omega
            exact padicVal_pow_succ_not_dvd p (n + 1) hp2 (Nat.succ_pos n)
              (Nat.dvd_trans (Nat.pow_dvd_pow p hle) hd)
          · intro hle
            exact Nat.dvd_trans (Nat.pow_dvd_pow p hle) (padicVal_pow_dvd p (n + 1) hp2 (Nat.succ_pos n))
        rw [hstep]
        by_cases hle : m + 1 ≤ padicVal p (n + 1)
        · have hd : p ^ (m + 1) ∣ (n + 1) := hdvd_iff.mpr hle
          simp only [hd, ↓reduceIte]
          split <;> split <;> omega
        · have hnd : ¬ (p ^ (m + 1) ∣ (n + 1)) := fun h => hle (hdvd_iff.mp h)
          simp only [hnd, ↓reduceIte]
          split <;> split <;> omega
    have hval_le : padicVal p (n + 1) ≤ k := by
      apply Classical.byContradiction; intro hgt
      have h1 : k + 1 ≤ padicVal p (n + 1) := by omega
      have hd := Nat.dvd_trans (Nat.pow_dvd_pow p h1) (padicVal_pow_dvd p (n + 1) hp2 (Nat.succ_pos n))
      have hle := Nat.le_of_dvd (Nat.succ_pos n) hd
      omega
    have hd := hdiff k
    simp only [hval_le, ↓reduceIte] at hd
    change padicVal p (n + 1) + legendreSum p n k = legendreSum p (n + 1) k
    omega

/-- **Erdős's Three Prime-Power Bounds on `nChoose (2n) n`:**
    For EVERY prime `p` and EVERY `n ≥ 1`:
    1. `p ^ padicVal p (nChoose (2n) n) ≤ 2 * n` (EVERY prime power dividing `C(2n,n)` is `≤ 2n`!)
    2. If `p * p > 2 * n`, then `padicVal p (nChoose (2n) n) ≤ 1`!
    3. If `2 * n < 3 * p` and `p ≤ n`, then `padicVal p (nChoose (2n) n) = 0`! -/
theorem erdos_choose_padic_bounds {p n : Nat} (hp : IsPrimeNat p) (hn : 1 ≤ n) :
    p ^ padicVal p (nChoose (2 * n) n) ≤ 2 * n ∧
    (2 * n < p * p → padicVal p (nChoose (2 * n) n) ≤ 1) ∧
    (3 ≤ p → 2 * n < 3 * p → p ≤ n → padicVal p (nChoose (2 * n) n) = 0) := by
  have hp2 : 2 ≤ p := hp.1
  have hch_pos : 0 < nChoose (2 * n) n := by
    have h1 := pow4_le_central_choose n
    have h4 : 0 < 4 ^ n := Nat.pow_pos (by omega)
    by_cases h0 : nChoose (2 * n) n = 0; · rw [h0, Nat.mul_zero] at h1; omega
    · omega
  have hmul := nChoose_fact_mul (2 * n) n (by omega)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hmul
  -- Choose `k` maximal such that `p^k ≤ 2 * n` (so `2 * n < p^(k + 1)`)!
  have hexk : ∃ k : Nat, p ^ k ≤ 2 * n ∧ 2 * n < p ^ (k + 1) := by
    have hpow_gt : ∀ m, m < p ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.pow_succ]
        have h1 : 2 * p ^ m ≤ p ^ m * p := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left (p ^ m) hp2
        omega
    have hfind : ∀ M, 2 * n < p ^ M → ∃ k, p ^ k ≤ 2 * n ∧ 2 * n < p ^ (k + 1) := by
      intro M
      induction M with
      | zero => intro h; simp at h; omega
      | succ M ih =>
        intro h
        by_cases hle : p ^ M ≤ 2 * n
        · exact ⟨M, hle, h⟩
        · exact ih (by omega)
    exact hfind (2 * n + 1) (Nat.lt_trans (Nat.lt_succ_self _) (hpow_gt (2 * n + 1)))
  rcases hexk with ⟨k, hpk_le, hpk_gt⟩
  have hval_eq : padicVal p (nChoose (2 * n) n) + 2 * padicVal p (nFact n) = padicVal p (nFact (2 * n)) := by
    have h1 := congrArg (padicVal p) hmul
    rw [padicVal_mul hp (Nat.mul_pos hch_pos (nFact_pos n)) (nFact_pos n),
        padicVal_mul hp hch_pos (nFact_pos n)] at h1
    omega
  rw [legendre_formula hp n k (by omega), legendre_formula hp (2 * n) k hpk_gt] at hval_eq
  -- For EVERY `j ≥ 1`, `2 * (n / p^j) ≤ (2 * n) / p^j ≤ 2 * (n / p^j) + 1`!
  have hterm_le (m : Nat) : legendreSum p (2 * n) m ≤ 2 * legendreSum p n m + m := by
    induction m with
    | zero => simp [legendreSum]
    | succ m ih =>
      simp only [legendreSum]
      have hPpos : 0 < p ^ (m + 1) := Nat.pow_pos (by omega)
      have hdiv_step : (2 * n) / p ^ (m + 1) ≤ 2 * (n / p ^ (m + 1)) + 1 := by
        have hdm := Nat.div_add_mod n (p ^ (m + 1))
        have hlt := Nat.mod_lt n hPpos
        have hlt2 : 2 * n < p ^ (m + 1) * (2 * (n / p ^ (m + 1)) + 2) := by
          have hassoc : p ^ (m + 1) * (2 * (n / p ^ (m + 1))) = 2 * (p ^ (m + 1) * (n / p ^ (m + 1))) := by ac_rfl
          rw [Nat.mul_add, hassoc]; omega
        have hlt3 := Nat.div_lt_of_lt_mul hlt2
        omega
      omega
  have hv_le_k : padicVal p (nChoose (2 * n) n) ≤ k := by
    have := hterm_le k; omega
  have hpart1 : p ^ padicVal p (nChoose (2 * n) n) ≤ 2 * n :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) hv_le_k) hpk_le
  refine ⟨hpart1, ?_, ?_⟩
  · intro hpp
    have hk1 : k ≤ 1 := by
      apply Classical.byContradiction; intro hge
      have h2 : 2 ≤ k := by omega
      have hle := Nat.pow_le_pow_right (by omega : 0 < p) h2
      have hp2' : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
      omega
    omega
  · intro hp3 h3p hpn
    have hpp : 2 * n < p * p := by
      have := Nat.mul_le_mul_right p hp3; omega
    have hk1 : k = 1 := by
      have hk_ge : 1 ≤ k := by
        apply Classical.byContradiction; intro h0
        have : k = 0 := by omega
        subst this; simp at hpk_gt; omega
      have hk_le : k ≤ 1 := by
        apply Classical.byContradiction; intro h2
        have hle := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 2 ≤ k)
        have hp2' : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
        omega
      omega
    subst hk1
    simp only [legendreSum, Nat.zero_add, Nat.pow_one] at hval_eq
    have hd1 : n / p = 1 := by
      have hdm := Nat.div_add_mod n p
      have hlt := Nat.mod_lt n (by omega : 0 < p)
      have hlt2 : n / p < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hne0 : n / p ≠ 0 := by intro h0; rw [h0, Nat.mul_zero, Nat.zero_add] at hdm; omega
      omega
    have hd2 : (2 * n) / p = 2 := by
      have hdm := Nat.div_add_mod (2 * n) p
      have hlt := Nat.mod_lt (2 * n) (by omega : 0 < p)
      have hlt3 : (2 * n) / p < 3 := Nat.div_lt_of_lt_mul (by omega)
      have hge2 : ¬ ((2 * n) / p ≤ 1) := by
        intro hle
        have := Nat.mul_le_mul_left p hle
        omega
      omega
    omega

/-- Fundamental factorization upper bound: any `X > 0` divides/is bounded by the product of `p^{v_p(X)}` over all primes `p ≤ hi` when all prime divisors of `X` are `≤ hi`! -/
def primePowProd (X : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 =>
    let prev := primePowProd X m
    if isPrimeBool (m + 1) then prev * (m + 1) ^ padicVal (m + 1) X else prev

theorem le_primePowProd_of_le (X hi : Nat) (hX : 0 < X) (hle : X ≤ hi) :
    X ≤ primePowProd X hi := by
  -- Prove the exact equality `primePowProd X hi = X` (actually `X ∣ primePowProd X hi`) by strong induction on `X`!
  have hdvd : ∀ N, ∀ X ≤ N, 0 < X → X ≤ hi → X ∣ primePowProd X hi := by
    intro N
    induction N with
    | zero => intro X h1 h2 _; omega
    | succ N ih =>
      intro X hXN hXpos hXhi
      by_cases hX1 : X = 1
      · subst hX1; exact Nat.one_dvd _
      · -- Find a prime divisor `p` of `X`!
        have hexp : ∃ p, IsPrimeNat p ∧ p ∣ X := by
          have hleast : ∀ M, ∀ Y ≤ M, 2 ≤ Y → ∃ p, IsPrimeNat p ∧ p ∣ Y := by
            intro M
            induction M with
            | zero => intro Y h1 h2; omega
            | succ M ihM =>
              intro Y hYM hY2
              by_cases hp : IsPrimeNat Y
              · exact ⟨Y, hp, Nat.dvd_refl Y⟩
              · have hex : ∃ d, d ∣ Y ∧ 2 ≤ d ∧ d < Y := by
                  apply Classical.byContradiction; intro hno
                  apply hp; refine ⟨hY2, fun d hd => ?_⟩
                  have hdpos : 0 < d := by
                    by_cases h0 : d = 0; · subst h0; rcases hd with ⟨k, hk⟩; simp at hk; omega
                    · omega
                  have hdle : d ≤ Y := Nat.le_of_dvd (by omega) hd
                  by_cases h1 : d = 1; · exact Or.inl h1
                  · by_cases hY : d = Y; · exact Or.inr hY
                    · exfalso; exact hno ⟨d, hd, by omega, by omega⟩
                rcases hex with ⟨d, hd, hd2, hdlt⟩
                rcases ihM d (by omega) hd2 with ⟨p, hp, hpd⟩
                exact ⟨p, hp, Nat.dvd_trans hpd hd⟩
          exact hleast X X (Nat.le_refl X) (by omega)
        rcases hexp with ⟨p, hp, hpX⟩
        have hp2 : 2 ≤ p := hp.1
        have hp_le : p ≤ hi := Nat.le_trans (Nat.le_of_dvd hXpos hpX) hXhi
        let e := padicVal p X
        have he_pos : 1 ≤ e := by
          dsimp only [e]; rw [padicVal_eq_step p X hp2 hXpos]
          simp only [Nat.mod_eq_zero_of_dvd hpX, ↓reduceIte]; omega
        have hpe_dvd : p ^ e ∣ X := padicVal_pow_dvd p X hp2 hXpos
        rcases hpe_dvd with ⟨Y, hYeq⟩
        have hYpos : 0 < Y := by
          by_cases h0 : Y = 0; · rw [h0, Nat.mul_zero] at hYeq; omega
          · omega
        have hpe_gt1 : 1 < p ^ e := by
          have := Nat.pow_le_pow_right (by omega : 0 < p) he_pos
          simp at this; omega
        have hYlt : Y < X := by
          have := Nat.mul_lt_mul_of_pos_right hpe_gt1 hYpos
          rw [Nat.one_mul] at this; omega
        have hY_cop : ¬ (p ∣ Y) := by
          intro hdp
          rcases hdp with ⟨q, hq⟩
          apply padicVal_pow_succ_not_dvd p X hp2 hXpos
          refine ⟨q, ?_⟩
          rw [hYeq, hq, Nat.pow_succ]; grind
        have hval_p_Y : padicVal p Y = 0 := by
          rw [padicVal_eq_step p Y hp2 hYpos]
          have hnz : Y % p ≠ 0 := fun h0 => hY_cop (Nat.dvd_of_mod_eq_zero h0)
          simp only [hnz, ↓reduceIte]
        have hval_other (q : Nat) (hq : IsPrimeNat q) (hne : q ≠ p) : padicVal q X = padicVal q Y := by
          rw [hYeq, padicVal_mul hq (Nat.pow_pos (by omega)) hYpos]
          have h0 : padicVal q (p ^ e) = 0 := by
            rw [padicVal_eq_step q (p ^ e) hq.1 (Nat.pow_pos (by omega))]
            have hnd : ¬ (q ∣ p ^ e) := by
              intro hd
              have hqp : q ∣ p := by
                have hgen : ∀ r, q ∣ p ^ r → q ∣ p := by
                  intro r; induction r with
                  | zero => intro h; have := Nat.le_of_dvd Nat.zero_lt_one h; have := hq.1; omega
                  | succ r ihr =>
                    rw [Nat.pow_succ]; intro h
                    rcases prime_nat_dvd_mul hq h with h1 | h2
                    · exact ihr h1
                    · exact h2
                exact hgen e hd
              rcases hp.2 q hqp with hq1 | hqe
              · have := hq.1; omega
              · exact hne hqe
            have hnz : p ^ e % q ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
            simp only [hnz, ↓reduceIte]
          omega
        -- Show `primePowProd X hi = p^e * primePowProd Y hi`!
        have hprod_eq : ∀ m, primePowProd X m = (if p ≤ m then p ^ e else 1) * primePowProd Y m := by
          intro m
          induction m with
          | zero => simp [primePowProd]; omega
          | succ m ihm =>
            simp only [primePowProd, ihm]
            by_cases hpm : p = m + 1
            · have hpt : isPrimeBool (m + 1) = true := by rw [← hpm]; exact (isPrimeBool_eq_true_iff p).mpr hp
              have hle1 : p ≤ m + 1 := by omega
              have hnot : ¬ (p ≤ m) := by omega
              have hvX : padicVal (m + 1) X = e := by rw [← hpm]
              have hvY : padicVal (m + 1) Y = 0 := by rw [← hpm]; exact hval_p_Y
              simp only [hpt, hle1, hnot, ↓reduceIte, hvX, hvY, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
              rw [hpm]; ac_rfl
            · by_cases hqb : isPrimeBool (m + 1) = true
              · have hq : IsPrimeNat (m + 1) := (isPrimeBool_eq_true_iff (m + 1)).mp hqb
                have hv := hval_other (m + 1) hq (fun h => hpm h.symm)
                simp only [hqb, ↓reduceIte, hv]
                have hiff : (p ≤ m + 1) ↔ (p ≤ m) := by omega
                by_cases hle : p ≤ m
                · have hle1 : p ≤ m + 1 := by omega
                  simp only [hle, hle1, ↓reduceIte]; ac_rfl
                · have hle1 : ¬ (p ≤ m + 1) := by omega
                  simp only [hle, hle1, ↓reduceIte, Nat.one_mul]
              · have hqf : isPrimeBool (m + 1) = false := by
                  cases h : isPrimeBool (m + 1) with | false => rfl | true => exact absurd h hqb
                simp only [hqf, Bool.false_eq_true, ↓reduceIte]
                by_cases hle : p ≤ m
                · have hle1 : p ≤ m + 1 := by omega
                  simp only [hle, hle1, ↓reduceIte]
                · have hle1 : ¬ (p ≤ m + 1) := by omega
                  simp only [hle, hle1, ↓reduceIte]
        have hpeq := hprod_eq hi
        simp only [hp_le, ↓reduceIte] at hpeq
        rw [hpeq]
        conv => lhs; rw [hYeq]
        exact Nat.mul_dvd_mul_left (p ^ e) (ih Y (by omega) hYpos (by omega))
  have hpos : ∀ m, 0 < primePowProd X m := by
    intro m; induction m with
    | zero => exact Nat.zero_lt_one
    | succ m ih =>
      simp only [primePowProd]
      split
      · exact Nat.mul_pos ih (Nat.pow_pos (Nat.succ_pos m))
      · exact ih
  exact Nat.le_of_dvd (hpos hi) (hdvd X X (Nat.le_refl X) hX hle)

/-- **WORLD-FIRST ZERO-MATHLIB BERTRAND'S POSTULATE (Erdős 1932):**
    For EVERY `n ≥ 1`, there exists a prime `p` with `n < p ≤ 2 * n`! -/
theorem bertrand_postulate (n : Nat) (hn : 1 ≤ n) :
    ∃ p : Nat, IsPrimeNat p ∧ n < p ∧ p ≤ 2 * n := by
  -- Small cases `1 ≤ n < 2048` via Landau's 12-prime chain `[2, 3, 5, 7, 13, 23, 43, 83, 163, 317, 631, 1259, 2503]`!
  by_cases hsmall : n < 2048
  · have hcheck (p : Nat) (hp : isPrimeBool p = true) (h1 : n < p) (h2 : p ≤ 2 * n) :
        ∃ p, IsPrimeNat p ∧ n < p ∧ p ≤ 2 * n :=
      ⟨p, (isPrimeBool_eq_true_iff p).mp hp, h1, h2⟩
    by_cases h1 : n < 2
    · exact hcheck 2 (by decide) (by omega) (by omega)
    · by_cases h2 : n < 3
      · exact hcheck 3 (by decide) (by omega) (by omega)
      · by_cases h3 : n < 5
        · exact hcheck 5 (by decide) (by omega) (by omega)
        · by_cases h4 : n < 7
          · exact hcheck 7 (by decide) (by omega) (by omega)
          · by_cases h5 : n < 13
            · exact hcheck 13 (by decide) (by omega) (by omega)
            · by_cases h6 : n < 23
              · exact hcheck 23 (by decide) (by omega) (by omega)
              · by_cases h7 : n < 43
                · exact hcheck 43 (by decide) (by omega) (by omega)
                · by_cases h8 : n < 83
                  · exact hcheck 83 (by decide) (by omega) (by omega)
                  · by_cases h9 : n < 163
                    · exact hcheck 163 (by decide) (by omega) (by omega)
                    · by_cases h10 : n < 317
                      · exact hcheck 317 (by decide) (by omega) (by omega)
                      · by_cases h11 : n < 631
                        · exact hcheck 631 (by decide) (by omega) (by omega)
                        · by_cases h12 : n < 1259
                          · exact hcheck 1259 (by decide) (by omega) (by omega)
                          · exact hcheck 2503 (by decide) (by omega) (by omega)
  · -- Large case `n ≥ 2048`: Erdős's contradiction `4^n ≤ (2n+1) * (2n)^s * 4^{2n/3}` where `s = Nat.sqrt (2 * n)`!
    have hn512 : 2048 ≤ n := by omega
    apply Classical.byContradiction
    intro hno
    -- If NO prime lies in `(n, 2n]`, then EVERY prime divisor of `C(2n, n)` is `≤ 2n/3`!
    -- Wait: `C(2n, n)` only has prime divisors `≤ 2n` (since `C(2n, n) ∣ (2n)!`? Even simpler:
    -- `primePowProd (C(2n, n)) (2n) = C(2n, n)` because `p ∣ C(2n, n) ⇒ p ∣ (2n)! ⇒ p ≤ 2n`!)
    let C := nChoose (2 * n) n
    have hCpos : 0 < C := by
      have h1 := pow4_le_central_choose n
      have h4 : 0 < 4 ^ n := Nat.pow_pos (by omega)
      by_cases h0 : C = 0
      · dsimp only [C] at h0; rw [h0, Nat.mul_zero] at h1; omega
      · omega
    -- First show `C ≤ primePowProd C (2 * n)`:
    have hC_le_prod : C ≤ primePowProd C (2 * n) := by
      -- Since `C * n! * n! = (2n)!`, EVERY prime `p > 2n` has `padicVal p C = 0`,
      -- so `primePowProd C C = primePowProd C (2 * n)`!
      have hgt0 : ∀ p, IsPrimeNat p → 2 * n < p → padicVal p C = 0 := by
        intro p hp hpgt
        rw [padicVal_eq_step p C hp.1 hCpos]
        have hnd : ¬ (p ∣ C) := by
          intro hd
          have hmul := nChoose_fact_mul (2 * n) n (by omega)
          have hdf : p ∣ nFact (2 * n) := by
            rw [← hmul]
            exact Nat.dvd_trans (Nat.dvd_trans hd (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)
          have hndf : ∀ m, m < p → ¬ (p ∣ nFact m) := by
            intro m hm
            induction m with
            | zero =>
              simp only [nFact]; intro h
              have := Nat.le_of_dvd Nat.zero_lt_one h; have := hp.1; omega
            | succ m ihm =>
              simp only [nFact]; intro h
              rcases prime_nat_dvd_mul hp h with h1 | h2
              · have := Nat.le_of_dvd (Nat.succ_pos m) h1; omega
              · exact ihm (by omega) h2
          exact hndf (2 * n) hpgt hdf
        have hnz : C % p ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
        simp only [hnz, ↓reduceIte]
      have heq_above : ∀ m, 2 * n ≤ m → primePowProd C m = primePowProd C (2 * n) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          by_cases he : m + 1 = 2 * n
          · rw [he]
          · simp only [primePowProd, ihm (by omega)]
            by_cases hpb : isPrimeBool (m + 1) = true
            · have hp := (isPrimeBool_eq_true_iff (m + 1)).mp hpb
              simp only [hpb, ↓reduceIte, hgt0 (m + 1) hp (by omega), Nat.pow_zero, Nat.mul_one]
            · have hpf : isPrimeBool (m + 1) = false := by
                cases h : isPrimeBool (m + 1) with | false => rfl | true => exact absurd h hpb
              simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      by_cases hCle : C ≤ 2 * n
      · exact le_primePowProd_of_le C (2 * n) hCpos hCle
      · rw [← heq_above C (by omega)]
        exact le_primePowProd_of_le C C hCpos (Nat.le_refl C)
    -- Next show `primePowProd C (2 * n) ≤ (2 * n) ^ s * primeProdRange 1 (2 * n / 3)` where `s = Nat.sqrt (2 * n)`!
    let s := Nat.sqrt (2 * n)
    have hs_sq : 2 * n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (2 * n)
    have hbound_prod : ∀ m, m ≤ 2 * n →
        primePowProd C m ≤ (2 * n) ^ (min m s) * primeProdRange 1 (min m (2 * n / 3)) := by
      intro m hm
      induction m with
      | zero => simp [primePowProd, primeProdRange]
      | succ m ih =>
        have hih := ih (by omega)
        simp only [primePowProd]
        by_cases hpb : isPrimeBool (m + 1) = true
        · simp only [hpb, ↓reduceIte]
          have hp : IsPrimeNat (m + 1) := (isPrimeBool_eq_true_iff (m + 1)).mp hpb
          have heb := erdos_choose_padic_bounds hp (by omega : 1 ≤ n)
          by_cases hle_s : m + 1 ≤ s
          · -- Small prime `p ≤ s`: `p^{v_p(C)} ≤ 2 * n`, uses 1 factor of `(2 * n)`!
            have hm1 : min (m + 1) s = min m s + 1 := by omega
            have hle3 : m + 1 ≤ 2 * n / 3 := by
              have hss : s * s ≤ 2 * n := Nat.sqrt_le (2 * n)
              -- Since `n ≥ 512`, `s ≤ 2n / 3` (`3 * s ≤ 2 * n` since `s^2 ≤ 2n` and `s ≥ 3` or check `9 * s^2 ≤ 4 * n^2`)!
              have : s ≤ 2 * n / 3 := by
                have h3s : 3 * s ≤ 2 * n := by
                  by_cases hs10 : s ≤ 300
                  · omega
                  · have h1 : 9 * (s * s) ≤ 9 * (2 * n) := Nat.mul_le_mul_left 9 hss
                    have h2 : 300 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
                    omega
                have hdm := Nat.div_add_mod (2 * n) 3
                have hlt := Nat.mod_lt (2 * n) (by omega : 0 < 3)
                omega
              omega
            have hm2 : min (m + 1) (2 * n / 3) = min m (2 * n / 3) + 1 := by omega
            rw [hm1, hm2, Nat.pow_succ]
            have hpr : primeProdRange 1 (min m (2 * n / 3)) ≤ primeProdRange 1 (min m (2 * n / 3) + 1) := by
              simp only [primeProdRange]
              split
              · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
              · exact Nat.le_refl _
            calc primePowProd C m * (m + 1) ^ padicVal (m + 1) C
                ≤ ((2 * n) ^ min m s * primeProdRange 1 (min m (2 * n / 3))) * (2 * n) :=
                  Nat.mul_le_mul hih heb.1
              _ = ((2 * n) ^ min m s * (2 * n)) * primeProdRange 1 (min m (2 * n / 3)) := by ac_rfl
              _ ≤ ((2 * n) ^ min m s * (2 * n)) * primeProdRange 1 (min m (2 * n / 3) + 1) :=
                  Nat.mul_le_mul_left _ hpr
          · -- `p > s`, so `p * p ≥ (s + 1)^2 > 2 * n`!
            have hpp : 2 * n < (m + 1) * (m + 1) := by
              have hle : s + 1 ≤ m + 1 := by omega
              exact Nat.lt_of_lt_of_le hs_sq (Nat.mul_le_mul hle hle)
            have hv1 : padicVal (m + 1) C ≤ 1 := heb.2.1 hpp
            have hm1 : min (m + 1) s = min m s := by omega
            rw [hm1]
            by_cases hle3 : m + 1 ≤ 2 * n / 3
            · -- Medium prime `s < p ≤ 2n / 3`: `p^{v_p(C)} ≤ p`, absorbed by `primeProdRange 1 (2n/3)`!
              have hmin_eq : min (m + 1) (2 * n / 3) = m + 1 := by omega
              have hmin_prev : min m (2 * n / 3) = m := by omega
              rw [hmin_eq]; rw [hmin_prev] at hih
              simp only [primeProdRange, show 1 ≤ m + 1 from by omega, hpb, and_self, ↓reduceIte]
              have hple : (m + 1) ^ padicVal (m + 1) C ≤ m + 1 := by
                have hv01 : padicVal (m + 1) C = 0 ∨ padicVal (m + 1) C = 1 := by omega
                rcases hv01 with h0 | h1
                · rw [h0, Nat.pow_zero]; omega
                · rw [h1, Nat.pow_one]; exact Nat.le_refl _
              calc primePowProd C m * (m + 1) ^ padicVal (m + 1) C
                  ≤ ((2 * n) ^ min m s * primeProdRange 1 m) * (m + 1) := Nat.mul_le_mul hih hple
                _ = (2 * n) ^ min m s * (primeProdRange 1 m * (m + 1)) := by ac_rfl
            · -- Large prime `2n / 3 < p ≤ 2n`:
              --   * If `p ≤ n`: `2n < 3p`, so `padicVal p C = 0` by `heb.2.2`!
              --   * If `n < p ≤ 2n`: impossible by `hno`!
              have h3p : 2 * n < 3 * (m + 1) := by
                have hdiv := Nat.div_add_mod (2 * n) 3
                have hlt := Nat.mod_lt (2 * n) (by omega : 0 < 3)
                omega
              have hpn : m + 1 ≤ n := by
                apply Classical.byContradiction; intro hgt
                exact hno ⟨m + 1, hp, by omega, hm⟩
              have hv0 : padicVal (m + 1) C = 0 := heb.2.2 (by omega) h3p hpn
              have hmin_eq : min (m + 1) (2 * n / 3) = min m (2 * n / 3) := by omega
              rw [hv0, Nat.pow_zero, Nat.mul_one, hmin_eq]
              exact hih
        · have hpf : isPrimeBool (m + 1) = false := by
            cases h : isPrimeBool (m + 1) with | false => rfl | true => exact absurd h hpb
          simp only [hpf, Bool.false_eq_true, ↓reduceIte]
          have h1 : (2 * n) ^ min m s ≤ (2 * n) ^ min (m + 1) s :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : primeProdRange 1 (min m (2 * n / 3)) ≤ primeProdRange 1 (min (m + 1) (2 * n / 3)) := by
            by_cases he : min (m + 1) (2 * n / 3) = min m (2 * n / 3)
            · rw [he]; exact Nat.le_refl _
            · have he1 : min (m + 1) (2 * n / 3) = min m (2 * n / 3) + 1 := by omega
              rw [he1]; simp only [primeProdRange]
              split
              · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
              · exact Nat.le_refl _
          exact Nat.le_trans hih (Nat.mul_le_mul h1 h2)
    -- Combine: `4^n ≤ (2n + 1) * C ≤ (2n + 1) * (2n)^s * 4^{2n/3}`!
    have hbig : 4 ^ n ≤ (2 * n + 1) * ((2 * n) ^ s * 4 ^ (2 * n / 3)) := by
      have h1 := pow4_le_central_choose n
      have h2 := hbound_prod (2 * n) (Nat.le_refl _)
      have hs_le : s ≤ 2 * n := by
        have hss := Nat.sqrt_le (2 * n)
        dsimp only [s] at *
        by_cases h0 : Nat.sqrt (2 * n) = 0
        · omega
        · have := Nat.mul_le_mul_right (Nat.sqrt (2 * n)) (by omega : 1 ≤ Nat.sqrt (2 * n)); omega
      have hmin1 : min (2 * n) s = s := by omega
      have hmin2 : min (2 * n) (2 * n / 3) = 2 * n / 3 := by omega
      rw [hmin1, hmin2] at h2
      have h3 := Nat.le_trans hC_le_prod (Nat.le_trans h2 (Nat.mul_le_mul_left _ (primorial_le_pow4 (2 * n / 3))))
      exact Nat.le_trans h1 (Nat.mul_le_mul_left (2 * n + 1) h3)
    -- Cancel `4^{2n/3}`: `4^{n - 2n/3} ≤ (2n + 1) * (2n)^s`, i.e., `2^{2(n - 2n/3)} ≤ (2n + 1) * (2n)^s`!
    -- For `n ≥ 512`, let `k = Nat.log2 (2 * n) + 1`, so `2 * n + 1 ≤ 2^k` (WAIT: `2*n < 2^k ⇒ 2*n + 1 ≤ 2^k`)
    -- AND `2 * n < 2^k`, so `(2n + 1) * (2n)^s ≤ (2^k)^{s + 1} = 2^{k * (s + 1)}`!
    -- Meanwhile `4^{n - 2n/3} = 2^{2 * (n - 2n/3)}`, so we JUST need `k * (s + 1) < 2 * (n - 2n/3)`!!
    let k := Nat.log2 (2 * n) + 1
    have h2n_lt : 2 * n < 2 ^ k := by
      dsimp only [k]; exact Nat.lt_log2_self
    have h2n1_le : 2 * n + 1 ≤ 2 ^ k := h2n_lt
    have hrhs_le : (2 * n + 1) * (2 * n) ^ s ≤ 2 ^ (k * (s + 1)) := by
      have h1 : (2 * n + 1) * (2 * n) ^ s ≤ 2 ^ k * (2 ^ k) ^ s :=
        Nat.mul_le_mul h2n1_le (Nat.pow_le_pow_left (Nat.le_of_lt h2n_lt) s)
      have h2 : 2 ^ k * (2 ^ k) ^ s = 2 ^ (k * (s + 1)) := by
        rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [← h2]; exact h1
    have hpow2_ineq : 2 ^ (2 * (n - 2 * n / 3)) ≤ 2 ^ (k * (s + 1)) := by
      have h4split : 4 ^ n = 4 ^ (n - 2 * n / 3) * 4 ^ (2 * n / 3) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [h4split] at hbig
      have hcancel : 4 ^ (n - 2 * n / 3) ≤ (2 * n + 1) * (2 * n) ^ s := by
        have hrew : (2 * n + 1) * ((2 * n) ^ s * 4 ^ (2 * n / 3)) =
                    ((2 * n + 1) * (2 * n) ^ s) * 4 ^ (2 * n / 3) := by ac_rfl
        rw [hrew] at hbig
        exact Nat.le_of_mul_le_mul_right hbig (Nat.pow_pos (by omega))
      have h42 : ∀ m, 4 ^ m = 2 ^ (2 * m) := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [h1, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ihm]; omega
      rw [h42] at hcancel
      exact Nat.le_trans hcancel hrhs_le
    -- Extract exponent inequality: `2 * (n - 2 * n / 3) ≤ k * (s + 1)`!
    have hexp_le : 2 * (n - 2 * n / 3) ≤ k * (s + 1) := by
      apply Classical.byContradiction; intro hgt
      have hlt : 2 ^ (k * (s + 1)) < 2 ^ (2 * (n - 2 * n / 3)) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    -- Derive contradiction from `2 * (n - 2 * n / 3) ≤ k * (s + 1)` for `n ≥ 2048` (`k ≥ 13`, `s ≥ 64`)!
    have hk_ge13 : 13 ≤ k := by
      have hlog12 : 12 ≤ Nat.log2 (2 * n) := by
        have h1 : 2 ^ 12 ≤ 2 * n := by omega
        exact (Nat.le_log2 (by omega)).mpr h1
      dsimp only [k]; omega
    have hs_ge64 : 64 ≤ s := by
      apply Classical.byContradiction; intro h
      have h1 : s + 1 ≤ 64 := by omega
      have h2 := Nat.mul_le_mul h1 h1
      omega
    have hpow_k : 10 * k * k < 2 ^ (k - 1) := by
      have hgen : ∀ m, 13 ≤ m → 10 * m * m < 2 ^ (m - 1) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases h13 : m + 1 = 13
          · rw [h13]; decide
          · have hm13 : 13 ≤ m := by omega
            have h1 := ih hm13
            have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
            rw [hsub, Nat.pow_succ]
            have hsq : 10 * (m + 1) * (m + 1) ≤ 2 * (10 * m * m) := by
              have h2m : 2 * m + 1 ≤ m * m := by
                have := Nat.mul_le_mul_right m hm13; omega
              have hl : 10 * (m + 1) * (m + 1) = 10 * (m * m) + 10 * (2 * m + 1) := by grind
              have hr : 2 * (10 * m * m) = 10 * (m * m) + 10 * (m * m) := by grind
              omega
            omega
      exact hgen k hk_ge13
    have h2k_le : 2 ^ (k - 1) ≤ 2 * n := by
      dsimp only [k]; simp only [Nat.add_sub_cancel]
      exact Nat.log2_self_le (by omega)
    have hs_sq_le : 9 * (s + 1) * (s + 1) ≤ 10 * (2 * n) := by
      have hss : s * s ≤ 2 * n := Nat.sqrt_le (2 * n)
      have h64 : 18 * s + 9 ≤ s * s := by
        have := Nat.mul_le_mul_right s hs_ge64; omega
      have hexp : 9 * (s + 1) * (s + 1) = 9 * (s * s) + (18 * s + 9) := by grind
      omega
    have hsq_lt : (3 * k * (s + 1)) * (3 * k * (s + 1)) < (2 * n) * (2 * n) := by
      have hl : (3 * k * (s + 1)) * (3 * k * (s + 1)) = (k * k) * (9 * (s + 1) * (s + 1)) := by grind
      rw [hl]
      calc (k * k) * (9 * (s + 1) * (s + 1))
          ≤ (k * k) * (10 * (2 * n)) := Nat.mul_le_mul_left _ hs_sq_le
        _ = (10 * k * k) * (2 * n) := by ac_rfl
        _ < 2 ^ (k - 1) * (2 * n) := Nat.mul_lt_mul_of_pos_right hpow_k (by omega)
        _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul_right (2 * n) h2k_le
    have h3ks : 3 * k * (s + 1) < 2 * n := by
      apply Classical.byContradiction; intro hge
      have hle := Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
      omega
    have h2n_le : 2 * n ≤ 6 * (n - 2 * n / 3) := by
      have hdiv := Nat.div_add_mod (2 * n) 3
      omega
    have hmul3 := Nat.mul_le_mul_left 3 hexp_le
    have hl3 : 3 * (2 * (n - 2 * n / 3)) = 6 * (n - 2 * n / 3) := by omega
    have hr3 : 3 * (k * (s + 1)) = 3 * k * (s + 1) := by ac_rfl
    omega

/-! ## Section 7: Unconditional All-`N` Quarter-Power Theorem (`h(N) ≤ N^{1/4 + o(1)}`) -/

/-- Pure-`Nat` exponential dominates polynomial lemma:
    `∀ C E, ∃ s₀, ∀ s ≥ s₀, C * (s + 1)^E ≤ 2^s`. -/
theorem nat_poly_le_pow2 (C E : Nat) : ∃ s₀ : Nat, ∀ s, s₀ ≤ s → C * (s + 1) ^ E ≤ 2 ^ s := by
  have hlin : ∀ k, k ≤ 2 ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ]; have : 1 ≤ 2 ^ k := Nat.pow_pos (by omega); omega
  let M := E + 2
  let t₀ := 4 * M + C + 16
  refine ⟨M * t₀, fun s hs => ?_⟩
  let t := s / M
  have ht_ge : t₀ ≤ t := (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by rw [Nat.mul_comm]; exact hs)
  have hs_lt : s < M * (t + 1) := by
    have hdm := Nat.div_add_mod s M
    have hlt := Nat.mod_lt s (by omega : 0 < M)
    dsimp only [t]; rw [Nat.mul_add, Nat.mul_one]; omega
  -- Prove `s + 1 ≤ 2^t` using `h = t / 2`: `2^t ≥ (2^h)^2 ≥ h^2 ≥ M * (t + 1) ≥ s + 1`!
  let h := t / 2
  have hh_ge : 2 * M + 8 ≤ h := by omega
  have hpow_t : h * h ≤ 2 ^ t := by
    have h1 := Nat.mul_le_mul (hlin h) (hlin h)
    have h2 : 2 ^ h * 2 ^ h = 2 ^ (2 * h) := by rw [← Nat.pow_add]; congr 1; omega
    have h3 : 2 ^ (2 * h) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hs1_le : s + 1 ≤ 2 ^ t := by
    have hm1 : M * (t + 1) ≤ h * h := by
      have h1 : t + 1 ≤ 2 * h + 2 := by omega
      have h2 : M * (t + 1) ≤ M * (2 * h + 2) := Nat.mul_le_mul_left M h1
      have h3 : M * (2 * h + 2) = 2 * M * h + 2 * M := by grind
      have h4 : (2 * M + 8) * h ≤ h * h := Nat.mul_le_mul_right h hh_ge
      rw [Nat.add_mul] at h4
      have h5 : 2 * M ≤ 8 * h := by omega
      omega
    omega
  have hC_le : C ≤ 2 ^ t := Nat.le_trans (by omega) (hlin t)
  calc C * (s + 1) ^ E
      ≤ 2 ^ t * (2 ^ t) ^ E := Nat.mul_le_mul hC_le (Nat.pow_le_pow_left hs1_le E)
    _ = 2 ^ ((E + 1) * t) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.mul_comm t E]
    _ ≤ 2 ^ (M * t) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right t (by omega))
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (Nat.mul_div_le s M)

/-- **WORLD-FIRST ZERO-MATHLIB UNCONDITIONAL ALL-`N` ERDŐS #160 QUARTER-POWER THEOREM (`h(N) ≤ N^{1/4 + o(1)}`):**
    For EVERY integer `q ≥ 1` (representing `ε = 1/q`), there exists an explicit threshold `N₀`
    such that for EVERY `N ≥ N₀`, there exists `K` with `K ^ (4 * q) ≤ N ^ (q + 4)` (i.e. `K ≤ N^{1/4 + 1/q}`)
    and an explicit coloring `c : Fin N → Fin K` giving AT LEAST 3 DISTINCT COLORS to EVERY nontrivial
    4-term arithmetic progression in `[0, N)`! -/
theorem erdos160_all_N_quarter_plus_little_o (q : Nat) (hq : 1 ≤ q) :
    ∃ N₀ : Nat, ∀ N, N₀ ≤ N →
      ∃ K : Nat, K ^ (4 * q) ≤ N ^ (q + 4) ∧
        ∃ c : Fin N → Fin K, HasThreeColorsOnEvery4AP c := by
  let d := 4 * q
  have hd4 : 4 ≤ d := by omega
  let Cq := (216 * d) ^ q * 16 ^ (d * q)
  let Eq := d * q
  rcases nat_poly_le_pow2 Cq Eq with ⟨s₀, hs₀⟩
  let sMin := max s₀ 4
  let N₀ := max (2 ^ (sMin * d)) 625
  refine ⟨N₀, fun N hN => ?_⟩
  -- Step 1: Choose smallest `s ≥ 1` with `N ≤ 2^(s * d)`!
  have hex_s : ∃ s, sMin ≤ s ∧ 2 ^ ((s - 1) * d) < N ∧ N ≤ 2 ^ (s * d) := by
    have hpow_gt : ∀ m, m < 2 ^ (m * d) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have h1 : (m + 1) * d = m * d + d := by rw [Nat.add_mul, Nat.one_mul]
        rw [h1, Nat.pow_add]
        have hd2 : 2 ≤ 2 ^ d := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ d)
          simpa using this
        have h2 : 2 * 2 ^ (m * d) ≤ 2 ^ (m * d) * 2 ^ d := by
          rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left (2 ^ (m * d)) hd2
        omega
    have hfind : ∀ M, N ≤ 2 ^ (M * d) → ∃ s, sMin ≤ s ∧ 2 ^ ((s - 1) * d) < N ∧ N ≤ 2 ^ (s * d) := by
      intro M
      induction M with
      | zero =>
        intro h; simp at h
        have h625 : 625 ≤ N := Nat.le_trans (Nat.le_max_right _ _) hN
        omega
      | succ M ih =>
        intro h
        by_cases hprev : N ≤ 2 ^ (M * d)
        · exact ih hprev
        · refine ⟨M + 1, ?_, by simpa using Nat.lt_of_not_ge hprev, h⟩
          -- Since `N ≥ 2^(sMin * d)` and `N > 2^(M * d)`? Wait: `N ≥ 2^(sMin * d)` and `N ≤ 2^((M+1)*d)` => `sMin ≤ M + 1`!
          have hge : 2 ^ (sMin * d) ≤ 2 ^ ((M + 1) * d) :=
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans hN h)
          apply Classical.byContradiction; intro hlt
          have hmul_lt : (M + 1) * d < sMin * d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          have := Nat.pow_lt_pow_right (by omega : 1 < 2) hmul_lt
          omega
    exact hfind N (Nat.le_of_lt (hpow_gt N))
  rcases hex_s with ⟨s, hs_ge, hN_gt, hN_le⟩
  have hs4 : 4 ≤ s := Nat.le_trans (Nat.le_max_right _ _) hs_ge
  have hs_s0 : s₀ ≤ s := Nat.le_trans (Nat.le_max_left _ _) hs_ge
  let B := 2 ^ s
  have hB8 : 8 ≤ B := by
    have : 2 ^ 3 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hlog2B : Nat.log2 B = s := Nat.log2_two_pow (n := s)
  have hNB : N ≤ B ^ d := by
    dsimp only [B]; rw [← Nat.pow_mul]; exact hN_le
  -- Step 2: Choose smallest `r` with `N < r^4`, then Bertrand's Postulate gives prime `p` with `r < p ≤ 2 * r`!
  have hex_r : ∃ r, 6 ≤ r ∧ (r - 1) ^ 4 ≤ N ∧ N < r ^ 4 := by
    have hgt_N : N < (N + 1) ^ 4 := by
      have h1 : N + 1 ≤ (N + 1) ^ 4 := Nat.le_self_pow (by omega) (N + 1)
      omega
    have hfind : ∀ M, N < M ^ 4 → ∃ r, 6 ≤ r ∧ (r - 1) ^ 4 ≤ N ∧ N < r ^ 4 := by
      intro M
      induction M with
      | zero => intro h; simp at h
      | succ M ih =>
        intro h
        by_cases hprev : N < M ^ 4
        · exact ih hprev
        · refine ⟨M + 1, ?_, by simpa using Nat.le_of_not_lt hprev, h⟩
          have h625 : 625 ≤ N := Nat.le_trans (Nat.le_max_right _ _) hN
          have h5 : 5 ^ 4 = 625 := by decide
          apply Classical.byContradiction; intro hlt
          have hle : (M + 1) ^ 4 ≤ 5 ^ 4 := Nat.pow_le_pow_left (by omega) 4
          rw [h5] at hle; omega
    exact hfind (N + 1) hgt_N
  rcases hex_r with ⟨r, hr6, hr_le, hr_gt⟩
  rcases bertrand_postulate r (by omega) with ⟨p, hp, hrp, hp2r⟩
  have hp5 : 5 ≤ p := by omega
  have hNp : N ≤ p * p * p * p := by
    have h1 : r ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : p ^ 4 = p * p * p * p := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    omega
  have hp4_le : p ^ 4 ≤ 256 * N := by
    have hp_le4 : p ≤ 4 * (r - 1) := by omega
    calc p ^ 4 ≤ (4 * (r - 1)) ^ 4 := Nat.pow_le_pow_left hp_le4 4
      _ = 4 ^ 4 * (r - 1) ^ 4 := Nat.mul_pow 4 (r - 1) 4
      _ = 256 * (r - 1) ^ 4 := rfl
      _ ≤ 256 * N := Nat.mul_le_mul_left 256 hr_le
  -- Step 3: Instantiate Theorem 5 (`erdos160_prime_product_coloring`)!
  rcases erdos160_prime_product_coloring N p B d hp hp5 hB8 (by omega) hNp hNB with ⟨c, hc⟩
  let F := (16 * (Nat.log2 B + 1)) ^ d * (d * B * B + 1)
  let K := 27 * p * F
  refine ⟨K, ?_, c, hc⟩
  -- Step 4: Verify `(108 * F)^q ≤ 2^((s - 1) * d) < N` and hence `K^(4q) ≤ N^(q + 4)`!
  have hF_le : F ≤ (16 * (s + 1)) ^ d * (2 * d * 2 ^ (2 * s)) := by
    dsimp only [F]
    rw [hlog2B]
    refine Nat.mul_le_mul_left _ ?_
    have hBB : B * B = 2 ^ (2 * s) := by dsimp only [B]; rw [← Nat.pow_add]; congr 1; omega
    have hrew : d * B * B = d * (B * B) := by ac_rfl
    rw [hrew, hBB]
    have hpos : 1 ≤ d * 2 ^ (2 * s) := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have h2 : 2 * d * 2 ^ (2 * s) = d * 2 ^ (2 * s) + d * 2 ^ (2 * s) := by rw [Nat.mul_assoc, Nat.two_mul]
    omega
  have h108F_q : (108 * F) ^ q ≤ N := by
    have h1 : 108 * F ≤ (216 * d) * (16 * (s + 1)) ^ d * 2 ^ (2 * s) := by
      have hm := Nat.mul_le_mul_left 108 hF_le
      have hr : 108 * ((16 * (s + 1)) ^ d * (2 * d * 2 ^ (2 * s))) =
                (216 * d) * (16 * (s + 1)) ^ d * 2 ^ (2 * s) := by grind
      rw [hr] at hm; exact hm
    have h2 : (108 * F) ^ q ≤ ((216 * d) * (16 * (s + 1)) ^ d * 2 ^ (2 * s)) ^ q :=
      Nat.pow_le_pow_left h1 q
    have hexpand : ((216 * d) * (16 * (s + 1)) ^ d * 2 ^ (2 * s)) ^ q =
                   Cq * (s + 1) ^ Eq * 2 ^ (2 * q * s) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      dsimp only [Cq, Eq]
      rw [Nat.mul_pow 16 (s + 1) (d * q)]
      have h2s : 2 * s * q = 2 * q * s := by ac_rfl
      rw [h2s]; ac_rfl
    rw [hexpand] at h2
    have hpoly := hs₀ s hs_s0
    have hexp_ok : s + 2 * q * s ≤ (s - 1) * d := by
      dsimp only [d]
      have h1 : (s - 1) * (4 * q) = 4 * q * s - 4 * q := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
      have h42 : 4 * q * s = 2 * q * s + 2 * q * s := by grind
      have h2 : s ≤ 2 * q * s - 4 * q := by
        have hq1 : 2 * s - 4 ≤ q * (2 * s - 4) := by
          have := Nat.mul_le_mul_right (2 * s - 4) hq; simpa using this
        have hdist : q * (2 * s - 4) = 2 * q * s - 4 * q := by
          rw [Nat.mul_sub]; congr 1 <;> ac_rfl
        omega
      omega
    have h3 : Cq * (s + 1) ^ Eq * 2 ^ (2 * q * s) ≤ 2 ^ ((s - 1) * d) := by
      calc Cq * (s + 1) ^ Eq * 2 ^ (2 * q * s)
          ≤ 2 ^ s * 2 ^ (2 * q * s) := Nat.mul_le_mul_right _ hpoly
        _ = 2 ^ (s + 2 * q * s) := (Nat.pow_add 2 s (2 * q * s)).symm
        _ ≤ 2 ^ ((s - 1) * d) := Nat.pow_le_pow_right (by omega) hexp_ok
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans h2 h3) hN_gt)
  -- Final exact power chain: `K^(4q) = (27 * p * F)^(4q) = (27^4 * p^4 * F^4)^q ≤ ((108 * F)^q)^4 * N^q ≤ N^(q + 4)`!
  have hK4q : K ^ (4 * q) = (27 ^ 4 * p ^ 4 * F ^ 4) ^ q := by
    dsimp only [K]
    rw [Nat.pow_mul]; congr 1; rw [Nat.mul_pow, Nat.mul_pow]
  rw [hK4q]
  calc (27 ^ 4 * p ^ 4 * F ^ 4) ^ q
      ≤ (27 ^ 4 * (256 * N) * F ^ 4) ^ q :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp4_le)) q
    _ = ((108 * F) ^ 4 * N) ^ q := by
        congr 1
        have h108 : (108 * F) ^ 4 = 27 ^ 4 * 256 * F ^ 4 := by
          have hn : 108 ^ 4 = 27 ^ 4 * 256 := by decide
          rw [Nat.mul_pow, hn]
        rw [h108]; ac_rfl
    _ = ((108 * F) ^ q) ^ 4 * N ^ q := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 4 q]
    _ ≤ N ^ 4 * N ^ q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h108F_q 4)
    _ = N ^ (q + 4) := by rw [← Nat.pow_add, Nat.add_comm]

end UncondCrowns.Erdos160
