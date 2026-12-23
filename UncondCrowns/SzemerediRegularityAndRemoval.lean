/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

UncondCrowns — Module 1 (`F01 / M01` & `F14 / S1`):
WORLD-FIRST ZERO-MATHLIB SZEMERÉDI WEIGHTED REGULARITY LEMMA,
RUZSA–SZEMERÉDI TRIANGLE REMOVAL LEMMA, UNCONDITIONAL AJTAI–SZEMERÉDI
2D CORNERS THEOREM `c₂(N) = o(N²)`, AND UNCONDITIONAL INTEGER &
ALL-ODD-ABELIAN ROTH'S THEOREM `r₃(N) = o(N)` / `r₃(G) = o(|G|)`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/
import UncondCrowns.RatCore

namespace UncondCrowns.RegularityAndRemoval

/-! ## Section 1: Exact Finite Natural Sums, Counts, & Partition Identities -/

def natSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

def natCount {n : Nat} (p : Fin n → Bool) : Nat :=
  natSum (fun i => if p i then 1 else 0)

theorem natSum_zero {n : Nat} : natSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih]

theorem natSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    natSum f = natSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem natSum_le_natSum {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    natSum f ≤ natSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [natSum]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem natSum_add {n : Nat} (f g : Fin n → Nat) :
    natSum (fun i => f i + g i) = natSum f + natSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem natSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    natSum (fun i => c * f i) = c * natSum f := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    simp only [natSum, ih (fun i => f i.castSucc), Nat.mul_add]

theorem natSum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    natSum (fun i => f i * c) = natSum f * c := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    simp only [natSum, ih (fun i => f i.castSucc), Nat.add_mul]

theorem natSum_const {n : Nat} (c : Nat) : natSum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    simp only [natSum, ih, Nat.succ_mul]

theorem natSum_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    natSum (fun i => natSum (fun j => f i j)) = natSum (fun j => natSum (fun i => f i j)) := by
  induction m with
  | zero => simp only [natSum]; exact natSum_zero.symm
  | succ m ih =>
    simp only [natSum, ih (fun i j => f i.castSucc j)]
    exact (natSum_add (fun j => natSum (fun i : Fin m => f i.castSucc j))
      (fun j => f (Fin.last m) j)).symm

theorem natSum_single {m : Nat} (k : Fin m) (val : Nat) :
    natSum (fun i : Fin m => if k == i then val else 0) = val := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [natSum]
    by_cases hlast : k.val = m
    · have hk : k = Fin.last m := Fin.ext hlast
      subst hk
      have h0 : natSum (fun i : Fin m => if Fin.last m == i.castSucc then val else 0) = 0 := by
        rw [natSum_congr (g := fun _ => 0)]
        · exact natSum_zero
        · intro i
          have hne : (Fin.last m == i.castSucc) = false := by
            simp [BEq.beq, Fin.ext_iff]; omega
          simp [hne]
      rw [h0]; simp
    · have hlt : k.val < m := by omega
      let k' : Fin m := ⟨k.val, hlt⟩
      have hlast0 : (k == Fin.last m) = false := by
        simp [BEq.beq, Fin.ext_iff]; omega
      simp only [hlast0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hcongr : natSum (fun i : Fin m => if k == i.castSucc then val else 0) =
                    natSum (fun i : Fin m => if k' == i then val else 0) := by
        refine natSum_congr (fun i => ?_)
        have heq : (k == i.castSucc) = (k' == i) := by
          simp [BEq.beq, Fin.ext_iff, k']
        rw [heq]
      rw [hcongr]
      exact ih k'

theorem natSum_partition {n m : Nat} (P : Fin n → Fin m) (f : Fin n → Nat) :
    natSum (fun i : Fin m => natSum (fun v : Fin n => if P v == i then f v else 0)) = natSum f := by
  rw [natSum_swap]
  exact natSum_congr (fun v => natSum_single (P v) (f v))

theorem natCount_le_card {n : Nat} (p : Fin n → Bool) : natCount p ≤ n := by
  unfold natCount
  have h := natSum_le_natSum (f := fun i : Fin n => if p i then 1 else 0) (g := fun _ => 1)
    (fun i => by cases p i <;> decide)
  rw [natSum_const, Nat.mul_one] at h
  exact h

theorem natCount_pos_of_witness {n : Nat} {p : Fin n → Bool} (v : Fin n) (hv : p v = true) :
    0 < natCount p := by
  unfold natCount
  induction n with
  | zero => exact Fin.elim0 v
  | succ n ih =>
    simp only [natSum]
    by_cases hlast : v.val = n
    · have hv' : v = Fin.last n := Fin.ext hlast
      subst hv'; rw [hv]; simp
    · have hlt : v.val < n := by omega
      have h1 := ih (p := fun i : Fin n => p i.castSucc) ⟨v.val, hlt⟩ hv
      omega

theorem natCount_eq_zero_iff {n : Nat} (p : Fin n → Bool) :
    natCount p = 0 ↔ ∀ v : Fin n, p v = false := by
  constructor
  · intro h0 v
    cases hv : p v with
    | false => rfl
    | true =>
      have hpos := natCount_pos_of_witness v hv
      omega
  · intro hf
    unfold natCount
    rw [natSum_congr (g := fun _ => 0) (fun i => by simp [hf i])]
    exact natSum_zero

theorem natCount_mono {n : Nat} {p q : Fin n → Bool}
    (h : ∀ v, p v = true → q v = true) : natCount p ≤ natCount q := by
  unfold natCount
  refine natSum_le_natSum (fun v => ?_)
  cases hp : p v with
  | false => simp
  | true => simp [h v hp]

theorem natCount_union_le {n : Nat} (p q : Fin n → Bool) :
    natCount (fun v => p v || q v) ≤ natCount p + natCount q := by
  unfold natCount
  rw [← natSum_add]
  refine natSum_le_natSum (fun v => ?_)
  cases hp : p v <;> cases hq : q v <;> simp [hp, hq]

theorem natCount_compl {n : Nat} (p : Fin n → Bool) :
    natCount p + natCount (fun v => !p v) = n := by
  unfold natCount
  rw [← natSum_add]
  have h1 : natSum (fun i : Fin n => (if p i then 1 else 0) + (if !p i then 1 else 0)) =
            natSum (fun _ : Fin n => 1) :=
    natSum_congr (fun i => by cases p i <;> decide)
  rw [h1, natSum_const, Nat.mul_one]

theorem natSum_eq_qsum {n : Nat} (f : Fin n → Nat) :
    QRat.ofNat (natSum f) ≈q qsum (fun i => QRat.ofNat (f i)) := by
  induction n with
  | zero => exact QRat.eqv_refl 0
  | succ n ih =>
    simp only [natSum, qsum]
    exact QRat.eqv_trans (QRat.ofNat_add_eqv _ _)
      (QRat.eqv_add_congr (ih (fun i => f i.castSucc)) (QRat.eqv_refl _))

/-! ## Section 2: Exact Weighted Variance Identity (Titu's Lemma & Irregular Boost) -/

/-- Exact rational density energy `e^2 / w` (or `0` when `w = 0`). -/
def ratioEnergy (e w : Nat) : QRat :=
  if h : 0 < w then QRat.mkFrac ((e * e : Nat) : Int) w h else 0

/-- Exact rational variance term `w * (e/w - E/W)^2` (or `0` when `w = 0`). -/
def ratioVar (e w E W : Nat) (hW : 0 < W) : QRat :=
  if h : 0 < w then
    let diff := QRat.mkFrac (e : Int) w h - QRat.mkFrac (E : Int) W hW
    QRat.ofNat w * (diff * diff)
  else 0

theorem ratioVar_nonneg (e w E W : Nat) (hW : 0 < W) :
    (0 : QRat) ≤ ratioVar e w E W hW := by
  unfold ratioVar
  split
  · exact QRat.mul_nonneg (by rw [QRat.zero_le_iff]; exact Int.natCast_nonneg w) (QRat.sq_nonneg _)
  · exact QRat.le_refl 0

/-- Pointwise algebraic identity for `w > 0`:
    `w * (e/w - E/W)^2 ≈ e^2/w - 2*(E/W)*e + (E^2/W^2)*w`. -/
theorem ratioVar_pointwise (e w E W : Nat) (hw : 0 < w) (hW : 0 < W) :
    ratioVar e w E W hW ≈q
    ratioEnergy e w - (QRat.mkFrac (2 * (E : Int)) W hW * QRat.ofNat e) +
    (QRat.mkFrac ((E * E : Nat) : Int) (W * W) (Nat.mul_pos hW hW) * QRat.ofNat w) := by
  unfold ratioVar ratioEnergy
  simp only [hw, ↓reduceDIte]
  -- Clear denominators directly in `Int`!
  let ei : Int := e; let wi : Int := w; let Ei : Int := E; let Wi : Int := W
  -- Wait: reduce both sides via QRat algebra!
  let x := QRat.mkFrac ei w hw
  let mu := QRat.mkFrac Ei W hW
  have h1 : QRat.ofNat w * ((x - mu) * (x - mu)) ≈q
            QRat.ofNat w * (x * x - QRat.ofNat 2 * x * mu + mu * mu) :=
    QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.sub_sq_eqv x mu)
  have h2 : QRat.ofNat w * (x * x - QRat.ofNat 2 * x * mu + mu * mu) ≈q
            QRat.ofNat w * (x * x) - QRat.ofNat w * (QRat.ofNat 2 * x * mu) +
            QRat.ofNat w * (mu * mu) := by
    have hmul_sub (a b c : QRat) : a * (b - c) ≈q a * b - a * c := by
      refine QRat.eqv_trans (QRat.mul_add_eqv a b (-c)) ?_
      refine QRat.eqv_add_congr (QRat.eqv_refl _) ?_
      change (a.num * (-c.num)) * ((a.den * c.den : Nat) : Int) =
             (-(a.num * c.num)) * ((a.den * c.den : Nat) : Int)
      rw [Int.mul_neg]
    exact QRat.eqv_trans (QRat.mul_add_eqv _ _ _)
      (QRat.eqv_add_congr (hmul_sub _ _ _) (QRat.eqv_refl _))
  -- Simplify each of the three products:
  have t1 : QRat.ofNat w * (x * x) ≈q QRat.mkFrac ((e * e : Nat) : Int) w hw := by
    change ((w : Int) * ((e : Int) * (e : Int))) * (w : Int) =
           ((e * e : Nat) : Int) * ((1 * (w * w) : Nat) : Int)
    simp only [Int.natCast_mul, Nat.one_mul]; ac_rfl
  have t2 : QRat.ofNat w * (QRat.ofNat 2 * x * mu) ≈q
            QRat.mkFrac (2 * (E : Int)) W hW * QRat.ofNat e := by
    change ((w : Int) * (2 * (e : Int) * (E : Int))) * ((W * 1 : Nat) : Int) =
           ((2 * (E : Int)) * (e : Int)) * ((1 * (1 * w * W) : Nat) : Int)
    simp only [Int.natCast_mul, Nat.one_mul, Nat.mul_one]; ac_rfl
  have t3 : QRat.ofNat w * (mu * mu) ≈q
            QRat.mkFrac ((E * E : Nat) : Int) (W * W) (Nat.mul_pos hW hW) * QRat.ofNat w := by
    change ((w : Int) * ((E : Int) * (E : Int))) * (((W * W) * 1 : Nat) : Int) =
           (((E * E : Nat) : Int) * (w : Int)) * ((1 * (W * W) : Nat) : Int)
    simp only [Int.natCast_mul, Nat.one_mul, Nat.mul_one]; ac_rfl
  exact QRat.eqv_trans h1 (QRat.eqv_trans h2 (QRat.eqv_add_congr (QRat.eqv_sub_congr t1 t2) t3))

/-- Exact weighted variance decomposition over `Fin k`:
    `∑_r ratioEnergy (e r) (w r) - E^2 / W ≈ ∑_r ratioVar (e r) (w r) E W`. -/
theorem qsum_weighted_variance_id {k : Nat} (e w : Fin k → Nat) (E W : Nat) (hW : 0 < W)
    (he : natSum e = E) (hw : natSum w = W) (hzero : ∀ r, w r = 0 → e r = 0) :
    qsum (fun r => ratioVar (e r) (w r) E W hW) ≈q
    qsum (fun r => ratioEnergy (e r) (w r)) - QRat.mkFrac ((E * E : Nat) : Int) W hW := by
  let c1 := QRat.mkFrac (2 * (E : Int)) W hW
  let c2 := QRat.mkFrac ((E * E : Nat) : Int) (W * W) (Nat.mul_pos hW hW)
  have hpt (r : Fin k) :
      ratioVar (e r) (w r) E W hW ≈q
      ratioEnergy (e r) (w r) - c1 * QRat.ofNat (e r) + c2 * QRat.ofNat (w r) := by
    by_cases hwr : 0 < w r
    · exact ratioVar_pointwise (e r) (w r) E W hwr hW
    · have hw0 : w r = 0 := by omega
      have he0 : e r = 0 := hzero r hw0
      unfold ratioVar ratioEnergy
      rw [dite_eq_right_iff.mpr (fun hc => absurd hc hwr),
          dite_eq_right_iff.mpr (fun hc => absurd hc hwr), hw0, he0]
      have h1 : c1 * QRat.ofNat 0 ≈q 0 := QRat.mul_zero_eqv c1
      have h2 : c2 * QRat.ofNat 0 ≈q 0 := QRat.mul_zero_eqv c2
      refine QRat.eqv_symm ?_
      refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_sub_congr (QRat.eqv_refl 0) h1) h2) ?_
      refine QRat.eqv_trans (QRat.add_zero_eqv _) ?_
      exact QRat.add_neg_eqv 0
  have hsum := QRat.eqv_trans (qsum_congr hpt)
    (QRat.eqv_trans (qsum_add _ _)
      (QRat.eqv_add_congr (qsum_sub _ _) (qsum_mul_left c2 (fun r => QRat.ofNat (w r)))))
  have hsum2 := QRat.eqv_trans hsum
    (QRat.eqv_add_congr
      (QRat.eqv_sub_congr (QRat.eqv_refl _) (qsum_mul_left c1 (fun r => QRat.ofNat (e r))))
      (QRat.eqv_refl _))
  have hE : qsum (fun r => QRat.ofNat (e r)) ≈q QRat.ofNat E :=
    QRat.eqv_trans (QRat.eqv_symm (natSum_eq_qsum e)) (by rw [he]; exact QRat.eqv_refl _)
  have hW' : qsum (fun r => QRat.ofNat (w r)) ≈q QRat.ofNat W :=
    QRat.eqv_trans (QRat.eqv_symm (natSum_eq_qsum w)) (by rw [hw]; exact QRat.eqv_refl _)
  have hterm1 : c1 * QRat.ofNat E ≈q QRat.mkFrac ((2 * (E * E) : Nat) : Int) W hW := by
    change (2 * (E : Int) * (E : Int)) * (W : Int) = ((2 * (E * E) : Nat) : Int) * ((W * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Nat.mul_one]; ac_rfl
  have hterm2 : c2 * QRat.ofNat W ≈q QRat.mkFrac ((E * E : Nat) : Int) W hW := by
    change (((E * E : Nat) : Int) * (W : Int)) * (W : Int) =
           ((E * E : Nat) : Int) * (((W * W) * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Nat.mul_one]; ac_rfl
  have hcomb : ∀ S : QRat,
      S - QRat.mkFrac ((2 * (E * E) : Nat) : Int) W hW + QRat.mkFrac ((E * E : Nat) : Int) W hW ≈q
      S - QRat.mkFrac ((E * E : Nat) : Int) W hW := by
    intro S
    change (S + -(QRat.mkFrac ((2 * (E * E) : Nat) : Int) W hW)) +
           QRat.mkFrac ((E * E : Nat) : Int) W hW ≈q
           S + -(QRat.mkFrac ((E * E : Nat) : Int) W hW)
    refine QRat.eqv_trans (QRat.add_assoc_eqv _ _ _) ?_
    refine QRat.eqv_add_congr (QRat.eqv_refl S) ?_
    change ((-(2 * ((E * E : Nat) : Int))) * (W : Int) + ((E * E : Nat) : Int) * (W : Int)) * (W : Int) =
           (-((E * E : Nat) : Int)) * ((W * W : Nat) : Int)
    simp only [Int.natCast_mul, Int.neg_mul]
    have h2 : 2 * ((E : Int) * (E : Int)) * (W : Int) =
              (E : Int) * (E : Int) * (W : Int) + (E : Int) * (E : Int) * (W : Int) := by
      rw [Int.mul_assoc]; omega
    have hl : -(2 * ((E : Int) * (E : Int)) * (W : Int)) + (E : Int) * (E : Int) * (W : Int) =
              -((E : Int) * (E : Int) * (W : Int)) := by omega
    rw [hl, Int.neg_mul, Int.mul_assoc]
  refine QRat.eqv_trans hsum2 ?_
  refine QRat.eqv_trans (QRat.eqv_add_congr
    (QRat.eqv_sub_congr (QRat.eqv_refl _) (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl c1) hE) hterm1))
    (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl c2) hW') hterm2)) ?_
  exact hcomb _

/-- Exact Titu's Lemma / Refinement Monotonicity (zero `sqrt`!). -/
theorem qsum_weighted_titu {k : Nat} (e w : Fin k → Nat) (E W : Nat) (hW : 0 < W)
    (he : natSum e = E) (hw : natSum w = W) (hzero : ∀ r, w r = 0 → e r = 0) :
    QRat.mkFrac ((E * E : Nat) : Int) W hW ≤ qsum (fun r => ratioEnergy (e r) (w r)) := by
  have hvar := qsum_weighted_variance_id e w E W hW he hw hzero
  have hnn : (0 : QRat) ≤ qsum (fun r => ratioVar (e r) (w r) E W hW) :=
    qsum_nonneg (fun r => ratioVar_nonneg _ _ _ _ hW)
  have hsub : (0 : QRat) ≤ qsum (fun r => ratioEnergy (e r) (w r)) - QRat.mkFrac ((E * E : Nat) : Int) W hW :=
    QRat.le_trans hnn (QRat.le_of_eqv hvar)
  exact (QRat.sub_nonneg_iff _ _).mp hsub

/-- Exact Irregular-Cell Boost: one cell `r₀` boosts energy by at least `ratioVar (e r₀) (w r₀) E W`. -/
theorem qsum_weighted_boost {k : Nat} (e w : Fin k → Nat) (E W : Nat) (hW : 0 < W)
    (he : natSum e = E) (hw : natSum w = W) (hzero : ∀ r, w r = 0 → e r = 0) (r₀ : Fin k) :
    QRat.mkFrac ((E * E : Nat) : Int) W hW + ratioVar (e r₀) (w r₀) E W hW ≤
    qsum (fun r => ratioEnergy (e r) (w r)) := by
  have hvar := qsum_weighted_variance_id e w E W hW he hw hzero
  have h1 : ratioVar (e r₀) (w r₀) E W hW ≤ qsum (fun r => ratioVar (e r) (w r) E W hW) :=
    single_le_qsum (fun r => ratioVar_nonneg _ _ _ _ hW) r₀
  have h2 : ratioVar (e r₀) (w r₀) E W hW ≤
            qsum (fun r => ratioEnergy (e r) (w r)) - QRat.mkFrac ((E * E : Nat) : Int) W hW :=
    QRat.le_trans h1 (QRat.le_of_eqv hvar)
  -- Add `E^2 / W` to both sides
  let B := QRat.mkFrac ((E * E : Nat) : Int) W hW
  let S := qsum (fun r => ratioEnergy (e r) (w r))
  have hadd := QRat.add_le_add (QRat.le_refl B) h2
  have hr : B + (S - B) ≈q S := by
    change B + (S + -B) ≈q S
    refine QRat.eqv_trans (QRat.add_comm_eqv B (S + -B)) ?_
    refine QRat.eqv_trans (QRat.add_assoc_eqv S (-B) B) ?_
    refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl S)
      (QRat.eqv_trans (QRat.add_comm_eqv (-B) B) (QRat.add_neg_eqv B))) ?_
    exact QRat.add_zero_eqv S
  exact QRat.le_trans hadd (QRat.le_of_eqv hr)

/-! ## Section 3: Finite Simple Graphs, `ε`-Regularity, and Weighted Energy -/

structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Directed edge count `e(S, T) = |{(u, v) ∈ S × T : adj u v}|`. -/
def edgeCount {n : Nat} (G : FinGraph n) (S T : Fin n → Bool) : Nat :=
  natSum (fun u => if S u then natCount (fun v => T v && G.adj u v) else 0)

theorem edgeCount_le_mul {n : Nat} (G : FinGraph n) (S T : Fin n → Bool) :
    edgeCount G S T ≤ natCount S * natCount T := by
  unfold edgeCount natCount
  have h1 : natSum (fun u => if S u then natSum (fun v => if T v && G.adj u v then 1 else 0) else 0) ≤
            natSum (fun u => (if S u then 1 else 0) * natSum (fun v => if T v then 1 else 0)) := by
    refine natSum_le_natSum (fun u => ?_)
    cases S u with
    | false => simp
    | true =>
      simp only [↓reduceIte, Nat.one_mul]
      refine natSum_le_natSum (fun v => ?_)
      cases T v <;> cases G.adj u v <;> decide
  rw [natSum_mul_right] at h1
  exact h1

theorem edgeCount_zero_of_left_zero {n : Nat} (G : FinGraph n) (S T : Fin n → Bool)
    (h : natCount S = 0) : edgeCount G S T = 0 := by
  have hle := edgeCount_le_mul G S T
  rw [h, Nat.zero_mul] at hle
  omega

theorem edgeCount_zero_of_right_zero {n : Nat} (G : FinGraph n) (S T : Fin n → Bool)
    (h : natCount T = 0) : edgeCount G S T = 0 := by
  have hle := edgeCount_le_mul G S T
  rw [h, Nat.mul_zero] at hle
  omega

theorem edgeCount_symm {n : Nat} (G : FinGraph n) (S T : Fin n → Bool) :
    edgeCount G S T = edgeCount G T S := by
  unfold edgeCount natCount
  have hrew (A B : Fin n → Bool) :
      natSum (fun u => if A u then natSum (fun v => if B v && G.adj u v then 1 else 0) else 0) =
      natSum (fun u => natSum (fun v => if A u && B v && G.adj u v then 1 else 0)) := by
    refine natSum_congr (fun u => ?_)
    cases A u with
    | false => simp [natSum_zero]
    | true => simp
  rw [hrew S T, hrew T S, natSum_swap]
  refine natSum_congr (fun v => natSum_congr (fun u => ?_))
  rw [G.symm u v]
  cases S u <;> cases T v <;> cases G.adj v u <;> rfl

/-- Partitioning `S` by `P : Fin n → Fin m` sums `edgeCount` additively. -/
theorem edgeCount_partition_left {n m : Nat} (G : FinGraph n) (P : Fin n → Fin m)
    (S T : Fin n → Bool) :
    natSum (fun i : Fin m => edgeCount G (fun u => S u && (P u == i)) T) = edgeCount G S T := by
  unfold edgeCount
  have h1 : ∀ i : Fin m,
      natSum (fun u => if (S u && (P u == i)) then natCount (fun v => T v && G.adj u v) else 0) =
      natSum (fun u => if P u == i then (if S u then natCount (fun v => T v && G.adj u v) else 0) else 0) := by
    intro i; refine natSum_congr (fun u => ?_)
    cases S u <;> cases (P u == i) <;> rfl
  rw [natSum_congr h1]
  exact natSum_partition P (fun u => if S u then natCount (fun v => T v && G.adj u v) else 0)

theorem edgeCount_partition_right {n m : Nat} (G : FinGraph n) (P : Fin n → Fin m)
    (S T : Fin n → Bool) :
    natSum (fun j : Fin m => edgeCount G S (fun v => T v && (P v == j))) = edgeCount G S T := by
  rw [natSum_congr (fun j => edgeCount_symm G S (fun v => T v && (P v == j)))]
  rw [edgeCount_partition_left G P T S]
  exact edgeCount_symm G T S

theorem natCount_partition {n m : Nat} (P : Fin n → Fin m) (S : Fin n → Bool) :
    natSum (fun i : Fin m => natCount (fun u => S u && (P u == i))) = natCount S := by
  unfold natCount
  have h1 : ∀ i : Fin m,
      natSum (fun u => if S u && (P u == i) then 1 else 0) =
      natSum (fun u => if P u == i then (if S u then 1 else 0) else 0) := by
    intro i; refine natSum_congr (fun u => ?_)
    cases S u <;> cases (P u == i) <;> rfl
  rw [natSum_congr h1]
  exact natSum_partition P (fun u => if S u then 1 else 0)

/-- Pair energy `|S||T| d(S, T)^2 = e(S, T)^2 / (|S||T|)`. -/
def pairEnergy {n : Nat} (G : FinGraph n) (S T : Fin n → Bool) : QRat :=
  ratioEnergy (edgeCount G S T) (natCount S * natCount T)

/-- Cleared-denominator `1/K`-regularity of pair `(S, T)`:
    for all `A ⊆ S, B ⊆ T` with `|A| ≥ |S|/K, |B| ≥ |T|/K, |A|>0, |B|>0`,
    `|d(A, B) - d(S, T)| < 1/K`, i.e.,
    `|e(A,B)|S||T| - e(S,T)|A||B|| * K < |A||B||S||T|`. -/
def IsEpsRegular {n : Nat} (G : FinGraph n) (K : Nat) (S T : Fin n → Bool) : Prop :=
  ∀ (A B : Fin n → Bool),
    (∀ u, A u = true → S u = true) →
    (∀ v, B v = true → T v = true) →
    0 < natCount A → 0 < natCount B →
    natCount S ≤ K * natCount A →
    natCount T ≤ K * natCount B →
    (((edgeCount G A B * natCount S * natCount T : Nat) : Int) -
     ((edgeCount G S T * natCount A * natCount B : Nat) : Int)).natAbs * K <
    natCount A * natCount B * natCount S * natCount T

/-- Part indicator `partOf P i`. -/
def partOf {n m : Nat} (P : Fin n → Fin m) (i : Fin m) : Fin n → Bool :=
  fun v => P v == i

/-- Total weighted energy of partition `P : Fin n → Fin m`: `∑_{i, j} pairEnergy G V_i V_j`. -/
def totalEnergy {n m : Nat} (G : FinGraph n) (P : Fin n → Fin m) : QRat :=
  qsum (fun i : Fin m => qsum (fun j : Fin m => pairEnergy G (partOf P i) (partOf P j)))

/-- Total energy is bounded above by `n^2`! -/
theorem totalEnergy_le_sq {n m : Nat} (G : FinGraph n) (P : Fin n → Fin m) :
    totalEnergy G P ≤ QRat.ofNat (n * n) := by
  unfold totalEnergy pairEnergy
  have hcell (i j : Fin m) :
      ratioEnergy (edgeCount G (partOf P i) (partOf P j))
        (natCount (partOf P i) * natCount (partOf P j)) ≤
      QRat.ofNat (natCount (partOf P i) * natCount (partOf P j)) := by
    unfold ratioEnergy
    split
    · next hpos =>
      have he := edgeCount_le_mul G (partOf P i) (partOf P j)
      let e := edgeCount G (partOf P i) (partOf P j)
      let w := natCount (partOf P i) * natCount (partOf P j)
      change ((e * e : Nat) : Int) * 1 ≤ (w : Int) * (w : Int)
      have hsq : e * e ≤ w * w := Nat.mul_le_mul he he
      simp only [Int.natCast_mul, Int.mul_one]
      exact_mod_cast hsq
    · rw [QRat.zero_le_iff]; exact Int.natCast_nonneg _
  have h1 := qsum_le_qsum (fun i => qsum_le_qsum (fun j => hcell i j))
  have hsum_part : natSum (fun i : Fin m => natCount (partOf P i)) = n := by
    have h := natCount_partition P (fun _ => true)
    have hl : natSum (fun i : Fin m => natCount (fun u => true && (P u == i))) =
              natSum (fun i : Fin m => natCount (partOf P i)) := by
      refine natSum_congr (fun i => ?_); unfold partOf; simp
    have hr : natCount (fun _ : Fin n => true) = n := by
      unfold natCount; simp [natSum_const]
    omega
  have hsum_sq :
      qsum (fun i : Fin m => qsum (fun j : Fin m =>
        QRat.ofNat (natCount (partOf P i) * natCount (partOf P j)))) ≈q
      QRat.ofNat (n * n) := by
    have hnat : natSum (fun i : Fin m => natSum (fun j : Fin m =>
                  natCount (partOf P i) * natCount (partOf P j))) = n * n := by
      rw [natSum_congr (fun i => natSum_mul_left (natCount (partOf P i)) (fun j => natCount (partOf P j)))]
      rw [natSum_mul_right, hsum_part]
    rw [← hnat]
    refine QRat.eqv_symm ?_
    refine QRat.eqv_trans (natSum_eq_qsum _) ?_
    exact qsum_congr (fun i => natSum_eq_qsum _)
  exact QRat.le_trans h1 (QRat.le_of_eqv hsum_sq)

/-! ## Section 4: Binary Refinement, Monotonicity, & Simultaneous Irregular Boost -/

/-- Refine a partition `P : Fin n → Fin m` by a single subset `S : Fin n → Bool`. -/
def refineOne {n m : Nat} (P : Fin n → Fin m) (S : Fin n → Bool) : Fin n → Fin (2 * m) :=
  fun v => ⟨2 * (P v).val + (if S v then 1 else 0), by
    have hv := (P v).isLt; cases S v <;> simp <;> omega⟩

/-- Refine a partition `P : Fin n → Fin m` by `r` subsets `subs : Fin r → (Fin n → Bool)`. -/
def refineMany {n : Nat} : {r m : Nat} → (Fin n → Fin m) → (Fin r → (Fin n → Bool)) →
    Fin n → Fin (m * 2 ^ r)
  | 0, m, P, _ => fun v => ⟨(P v).val, by rw [Nat.pow_zero, Nat.mul_one]; exact (P v).isLt⟩
  | r + 1, m, P, subs =>
    let Q := refineMany P (fun k : Fin r => subs k.castSucc)
    fun v => ⟨2 * (Q v).val + (if subs (Fin.last r) v then 1 else 0), by
      have hQ := (Q v).isLt
      have hpow : m * 2 ^ (r + 1) = 2 * (m * 2 ^ r) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hpow]
      cases subs (Fin.last r) v <;> simp <;> omega⟩

/-- Refinement relation: `Q` refines `P` via a projection `proj : Fin m' → Fin m`. -/
def Refines {n m m' : Nat} (Q : Fin n → Fin m') (P : Fin n → Fin m) : Prop :=
  ∃ proj : Fin m' → Fin m, ∀ v : Fin n, proj (Q v) = P v

theorem refines_refl {n m : Nat} (P : Fin n → Fin m) : Refines P P :=
  ⟨id, fun _ => rfl⟩

theorem refines_trans {n m1 m2 m3 : Nat} {P1 : Fin n → Fin m1} {P2 : Fin n → Fin m2}
    {P3 : Fin n → Fin m3} (h12 : Refines P1 P2) (h23 : Refines P2 P3) : Refines P1 P3 := by
  rcases h12 with ⟨f, hf⟩; rcases h23 with ⟨g, hg⟩
  exact ⟨fun i => g (f i), fun v => by dsimp only; rw [hf v, hg v]⟩

theorem refineOne_refines {n m : Nat} (P : Fin n → Fin m) (S : Fin n → Bool) :
    Refines (refineOne P S) P := by
  refine ⟨fun i => ⟨i.val / 2, by have hi := i.isLt; omega⟩, fun v => ?_⟩
  apply Fin.ext
  change (2 * (P v).val + (if S v then 1 else 0)) / 2 = (P v).val
  cases S v <;> simp <;> omega

private theorem lt_mul_pow_zero {x m : Nat} (h : x < m * 2 ^ 0) : x < m := by
  rw [Nat.pow_zero, Nat.mul_one] at h; exact h

private theorem lt_mul_comm_nat {x a b : Nat} (h : x < a * b) : x < b * a := by
  rw [Nat.mul_comm] at h; exact h

theorem refineMany_refines {n r m : Nat} (P : Fin n → Fin m) (subs : Fin r → (Fin n → Bool)) :
    Refines (refineMany P subs) P := by
  induction r with
  | zero =>
    refine ⟨fun i => ⟨i.val, lt_mul_pow_zero i.isLt⟩, fun _ => Fin.ext rfl⟩
  | succ r ih =>
    rcases ih (fun k : Fin r => subs k.castSucc) with ⟨proj, hproj⟩
    refine ⟨fun i => proj ⟨i.val / 2, by
      have hi := i.isLt
      have hpow : m * 2 ^ (r + 1) = 2 * (m * 2 ^ r) := by rw [Nat.pow_succ]; ac_rfl
      omega⟩, fun v => ?_⟩
    simp only [refineMany]
    have hdiv : (2 * (refineMany P (fun k : Fin r => subs k.castSucc) v).val +
        if subs (Fin.last r) v = true then 1 else 0) / 2 =
        (refineMany P (fun k : Fin r => subs k.castSucc) v).val := by
      cases subs (Fin.last r) v <;> simp <;> omega
    have hlt_v : (2 * (refineMany P (fun k : Fin r => subs k.castSucc) v).val +
        if subs (Fin.last r) v = true then 1 else 0) / 2 < m * 2 ^ r := by
      rw [hdiv]; exact (refineMany P (fun k : Fin r => subs k.castSucc) v).isLt
    have hfin : (⟨(2 * (refineMany P (fun k : Fin r => subs k.castSucc) v).val +
        if subs (Fin.last r) v = true then 1 else 0) / 2, hlt_v⟩ : Fin (m * 2 ^ r)) =
        refineMany P (fun k : Fin r => subs k.castSucc) v := Fin.ext hdiv
    rw [hfin, hproj v]

/-- `refineMany` respects every predicate `subs k` (constant on every part of `refineMany`). -/
theorem refineMany_respects {n r m : Nat} (P : Fin n → Fin m) (subs : Fin r → (Fin n → Bool))
    (k : Fin r) : ∃ f : Fin (m * 2 ^ r) → Bool, ∀ v : Fin n, f (refineMany P subs v) = subs k v := by
  induction r with
  | zero => exact Fin.elim0 k
  | succ r ih =>
    by_cases hlast : k.val = r
    · have hk : k = Fin.last r := Fin.ext hlast
      subst hk
      refine ⟨fun i => i.val % 2 == 1, fun v => ?_⟩
      simp only [refineMany]
      cases subs (Fin.last r) v <;> simp <;> omega
    · have hlt : k.val < r := by omega
      let k' : Fin r := ⟨k.val, hlt⟩
      have hk : k'.castSucc = k := Fin.ext rfl
      rcases ih (fun j : Fin r => subs j.castSucc) k' with ⟨f, hf⟩
      refine ⟨fun i => f ⟨i.val / 2, by
        have hi := i.isLt
        have hpow : m * 2 ^ (r + 1) = 2 * (m * 2 ^ r) := by rw [Nat.pow_succ]; ac_rfl
        omega⟩, fun v => ?_⟩
      simp only [refineMany]
      have hdiv : (2 * (refineMany P (fun j : Fin r => subs j.castSucc) v).val +
          if subs (Fin.last r) v = true then 1 else 0) / 2 =
          (refineMany P (fun j : Fin r => subs j.castSucc) v).val := by
        cases subs (Fin.last r) v <;> simp <;> omega
      have hlt_v : (2 * (refineMany P (fun j : Fin r => subs j.castSucc) v).val +
          if subs (Fin.last r) v = true then 1 else 0) / 2 < m * 2 ^ r := by
        rw [hdiv]; exact (refineMany P (fun j : Fin r => subs j.castSucc) v).isLt
      have hfin : (⟨(2 * (refineMany P (fun j : Fin r => subs j.castSucc) v).val +
          if subs (Fin.last r) v = true then 1 else 0) / 2, hlt_v⟩ : Fin (m * 2 ^ r)) =
          refineMany P (fun j : Fin r => subs j.castSucc) v := Fin.ext hdiv
      rw [hfin, hf v, hk]

/-- Any refinement `Q` of `P` only shrinks part sizes! -/
theorem refines_partSize_le {n m m' : Nat} {Q : Fin n → Fin m'} {P : Fin n → Fin m}
    (h : Refines Q P) (M : Nat) (hP : ∀ i : Fin m, natCount (partOf P i) ≤ M) :
    ∀ j : Fin m', natCount (partOf Q j) ≤ M := by
  rcases h with ⟨proj, hproj⟩
  intro j
  have hsub : natCount (partOf Q j) ≤ natCount (partOf P (proj j)) := by
    refine natCount_mono (fun v hv => ?_)
    unfold partOf at hv ⊢
    simp only [beq_iff_eq] at hv ⊢
    rw [← hproj v, hv]
  exact Nat.le_trans hsub (hP (proj j))

/-- Bijection between `Fin a × Fin b` and `Fin (a * b)` for flattening double sums. -/
theorem qsum_zero_mul {b : Nat} (g : Fin (0 * b) → QRat) : qsum g = 0 := by
  have heq : 0 * b = 0 := Nat.zero_mul b
  revert g; rw [heq]; intro g; rfl

theorem qsum_double_eq_flat {a b : Nat} (f : Fin a → Fin b → QRat) :
    qsum (fun i : Fin a => qsum (fun j : Fin b => f i j)) ≈q
    qsum (fun k : Fin (a * b) =>
      f ⟨k.val / b, Nat.div_lt_of_lt_mul (lt_mul_comm_nat k.isLt)⟩
        ⟨k.val % b, Nat.mod_lt k.val (by
          by_cases hb : b = 0
          · subst hb; have hk := k.isLt; simp at hk
          · omega)⟩) := by
  induction a with
  | zero =>
    simp only [qsum]
    rw [qsum_zero_mul]
    exact QRat.eqv_refl 0
  | succ a ih =>
    have hsplit : ∀ (m c : Nat) (g : Fin (m + c) → QRat),
        qsum g ≈q qsum (fun i : Fin m => g ⟨i.val, by have := i.isLt; omega⟩) +
                  qsum (fun j : Fin c => g ⟨m + j.val, by have := j.isLt; omega⟩) := by
      intro m c
      induction c with
      | zero =>
        intro g
        simp only [qsum]
        refine QRat.eqv_trans (qsum_congr (fun i => ?_)) (QRat.eqv_symm (QRat.add_zero_eqv _))
        rfl
      | succ c ihc =>
        intro g
        simp only [qsum]
        have h1 := ihc (fun x : Fin (m + c) => g x.castSucc)
        refine QRat.eqv_trans (QRat.eqv_add_congr h1 (QRat.eqv_refl _)) ?_
        exact QRat.add_assoc_eqv _ _ _
    have hmul : (a + 1) * b = a * b + b := by rw [Nat.add_mul, Nat.one_mul]
    have hdiv_lt_add : ∀ {x : Nat}, x < a * b + b → x / b < a + 1 := by
      intro x hx
      have h1 : x < b * (a + 1) := by rw [Nat.mul_comm, hmul]; exact hx
      exact Nat.div_lt_of_lt_mul h1
    have hcast : ∀ (N1 N2 : Nat) (heq : N1 = N2) (g1 : Fin N1 → QRat) (g2 : Fin N2 → QRat),
        (∀ i : Fin N1, g1 i ≈q g2 ⟨i.val, heq ▸ i.isLt⟩) → qsum g1 ≈q qsum g2 := by
      intro N1 N2 heq
      subst heq
      intro g1 g2 h
      exact qsum_congr h
    have hflat := hsplit (a * b) b (fun k : Fin (a * b + b) =>
      f ⟨k.val / b, hdiv_lt_add k.isLt⟩
        ⟨k.val % b, Nat.mod_lt k.val (by
          by_cases hb : b = 0
          · subst hb; have hk := k.isLt; simp at hk
          · omega)⟩)
    have hcast_eq := hcast ((a + 1) * b) (a * b + b) hmul
      (fun k : Fin ((a + 1) * b) =>
        f ⟨k.val / b, Nat.div_lt_of_lt_mul (lt_mul_comm_nat k.isLt)⟩
          ⟨k.val % b, Nat.mod_lt k.val (by
            by_cases hb : b = 0
            · subst hb; have hk := k.isLt; simp at hk
            · omega)⟩)
      (fun k : Fin (a * b + b) =>
        f ⟨k.val / b, hdiv_lt_add k.isLt⟩
          ⟨k.val % b, Nat.mod_lt k.val (by
            by_cases hb : b = 0
            · subst hb; have hk := k.isLt; simp at hk
            · omega)⟩)
      (fun _ => QRat.eqv_refl _)
    simp only [qsum]
    refine QRat.eqv_trans (QRat.eqv_add_congr (ih (fun i j => f i.castSucc j)) (QRat.eqv_refl _)) ?_
    refine QRat.eqv_trans ?_ (QRat.eqv_symm (QRat.eqv_trans hcast_eq hflat))
    refine QRat.eqv_add_congr ?_ ?_
    · exact qsum_congr (fun k => QRat.eqv_refl _)
    · refine qsum_congr (fun j => ?_)
      have hbpos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hdiv : (a * b + j.val) / b = a := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (a * b + j.val) % b = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have hsum_lt : a * b + j.val < a * b + b := by have := j.isLt; omega
      have hf1 : (⟨(a * b + j.val) / b, hdiv_lt_add hsum_lt⟩ : Fin (a + 1)) = Fin.last a :=
        Fin.ext hdiv
      have hf2 : (⟨(a * b + j.val) % b, Nat.mod_lt _ hbpos⟩ : Fin b) = j := Fin.ext hmod
      show f (Fin.last a) j ≈q f ⟨(a * b + j.val) / b, hdiv_lt_add hsum_lt⟩ ⟨(a * b + j.val) % b, Nat.mod_lt _ hbpos⟩
      rw [hf1, hf2]
      exact QRat.eqv_refl _

theorem natSum_double_eq_flat {a b : Nat} (f : Fin a → Fin b → Nat) :
    natSum (fun i : Fin a => natSum (fun j : Fin b => f i j)) =
    natSum (fun k : Fin (a * b) =>
      f ⟨k.val / b, Nat.div_lt_of_lt_mul (lt_mul_comm_nat k.isLt)⟩
        ⟨k.val % b, Nat.mod_lt k.val (by
          by_cases hb : b = 0
          · subst hb; have hk := k.isLt; simp at hk
          · omega)⟩) := by
  have hq1 := natSum_eq_qsum (fun i : Fin a => natSum (fun j : Fin b => f i j))
  have hq2 := qsum_congr (fun i : Fin a => natSum_eq_qsum (fun j : Fin b => f i j))
  have hq3 := qsum_double_eq_flat (fun i j => QRat.ofNat (f i j))
  have hq4 := QRat.eqv_symm (natSum_eq_qsum (fun k : Fin (a * b) =>
      f ⟨k.val / b, Nat.div_lt_of_lt_mul (lt_mul_comm_nat k.isLt)⟩
        ⟨k.val % b, Nat.mod_lt k.val (by
          by_cases hb : b = 0
          · subst hb; have hk := k.isLt; simp at hk
          · omega)⟩))
  have heqv := QRat.eqv_trans (QRat.eqv_trans (QRat.eqv_trans hq1 hq2) hq3) hq4
  have hint : ((natSum (fun i : Fin a => natSum (fun j : Fin b => f i j)) : Nat) : Int) =
      ((natSum (fun k : Fin (a * b) =>
        f ⟨k.val / b, Nat.div_lt_of_lt_mul (lt_mul_comm_nat k.isLt)⟩
          ⟨k.val % b, Nat.mod_lt k.val (by
            by_cases hb : b = 0
            · subst hb; have hk := k.isLt; simp at hk
            · omega)⟩) : Nat) : Int) := by
    simpa [QRat.eqv, QRat.ofNat] using heqv
  exact Int.ofNat.inj hint

/-- Sub-partition monotonicity of `pairEnergy` for ANY pair `(S, T)` partitioned by `P1, P2`. -/
theorem pairEnergy_le_partition {n m1 m2 : Nat} (G : FinGraph n) (S T : Fin n → Bool)
    (P1 : Fin n → Fin m1) (P2 : Fin n → Fin m2) :
    pairEnergy G S T ≤
    qsum (fun i : Fin m1 => qsum (fun j : Fin m2 =>
      pairEnergy G (fun u => S u && (P1 u == i)) (fun v => T v && (P2 v == j)))) := by
  by_cases hW : 0 < natCount S * natCount T
  · let eF : Fin (m1 * m2) → Nat := fun k =>
      let i : Fin m1 := ⟨k.val / m2, Nat.div_lt_of_lt_mul (lt_mul_comm_nat k.isLt)⟩
      let j : Fin m2 := ⟨k.val % m2, Nat.mod_lt k.val (by
        by_cases h : m2 = 0
        · subst h; have hk := k.isLt; simp at hk
        · omega)⟩
      edgeCount G (fun u => S u && (P1 u == i)) (fun v => T v && (P2 v == j))
    let wF : Fin (m1 * m2) → Nat := fun k =>
      let i : Fin m1 := ⟨k.val / m2, Nat.div_lt_of_lt_mul (lt_mul_comm_nat k.isLt)⟩
      let j : Fin m2 := ⟨k.val % m2, Nat.mod_lt k.val (by
        by_cases h : m2 = 0
        · subst h; have hk := k.isLt; simp at hk
        · omega)⟩
      natCount (fun u => S u && (P1 u == i)) * natCount (fun v => T v && (P2 v == j))
    have heSum : natSum eF = edgeCount G S T := by
      rw [← natSum_double_eq_flat (fun i j =>
        edgeCount G (fun u => S u && (P1 u == i)) (fun v => T v && (P2 v == j)))]
      rw [natSum_congr (fun i => edgeCount_partition_right G P2 (fun u => S u && (P1 u == i)) T)]
      exact edgeCount_partition_left G P1 S T
    have hwSum : natSum wF = natCount S * natCount T := by
      rw [← natSum_double_eq_flat (fun i j =>
        natCount (fun u => S u && (P1 u == i)) * natCount (fun v => T v && (P2 v == j)))]
      rw [natSum_congr (fun i => by
        rw [natSum_mul_left, natCount_partition P2 T])]
      rw [natSum_mul_right, natCount_partition P1 S]
    have hzero : ∀ k, wF k = 0 → eF k = 0 := by
      intro k hk
      have hle : eF k ≤ wF k := edgeCount_le_mul G _ _
      omega
    have htitu := qsum_weighted_titu eF wF (edgeCount G S T) (natCount S * natCount T) hW
      heSum hwSum hzero
    unfold pairEnergy ratioEnergy
    simp only [hW, ↓reduceDIte]
    exact QRat.le_trans htitu (QRat.le_of_eqv (QRat.eqv_symm (qsum_double_eq_flat _)))
  · unfold pairEnergy ratioEnergy
    simp only [hW, ↓reduceDIte]
    refine qsum_nonneg (fun i => qsum_nonneg (fun j => ?_))
    split
    · rw [QRat.zero_le_iff]; exact Int.natCast_nonneg _
    · exact QRat.le_refl 0

/-- 2×2 irregular-pair boost: splitting `(S, T)` along an irregular witness `(A, B) ⊆ S × T`
    boosts pair energy by at least `(1/K^4) * |S| * |T|`! -/
theorem pairEnergy_irregular_boost {n : Nat} (G : FinGraph n) (K : Nat) (hK : 0 < K)
    (S T A B : Fin n → Bool)
    (hAS : ∀ u, A u = true → S u = true) (hBT : ∀ v, B v = true → T v = true)
    (hApos : 0 < natCount A) (hBpos : 0 < natCount B)
    (hASz : natCount S ≤ K * natCount A) (hBSz : natCount T ≤ K * natCount B)
    (hdiff : natCount A * natCount B * natCount S * natCount T ≤
      (((edgeCount G A B * natCount S * natCount T : Nat) : Int) -
       ((edgeCount G S T * natCount A * natCount B : Nat) : Int)).natAbs * K) :
    pairEnergy G S T +
      QRat.mkFrac ((natCount S * natCount T : Nat) : Int) (K * K * K * K)
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK hK) hK) hK) ≤
    qsum (fun a : Fin 2 => qsum (fun b : Fin 2 =>
      pairEnergy G
        (fun u => S u && ((if A u then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩) == a))
        (fun v => T v && ((if B v then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩) == b)))) := by
  let PA : Fin n → Fin 2 := fun u => if A u then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let PB : Fin n → Fin 2 := fun v => if B v then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hSpos : 0 < natCount S := Nat.lt_of_lt_of_le hApos (natCount_mono hAS)
  have hTpos : 0 < natCount T := Nat.lt_of_lt_of_le hBpos (natCount_mono hBT)
  have hW : 0 < natCount S * natCount T := Nat.mul_pos hSpos hTpos
  let eF : Fin (2 * 2) → Nat := fun k =>
    let a : Fin 2 := ⟨k.val / 2, by have := k.isLt; omega⟩
    let b : Fin 2 := ⟨k.val % 2, by have := k.isLt; omega⟩
    edgeCount G (fun u => S u && (PA u == a)) (fun v => T v && (PB v == b))
  let wF : Fin (2 * 2) → Nat := fun k =>
    let a : Fin 2 := ⟨k.val / 2, by have := k.isLt; omega⟩
    let b : Fin 2 := ⟨k.val % 2, by have := k.isLt; omega⟩
    natCount (fun u => S u && (PA u == a)) * natCount (fun v => T v && (PB v == b))
  have heSum : natSum eF = edgeCount G S T := by
    rw [← natSum_double_eq_flat (fun a b =>
      edgeCount G (fun u => S u && (PA u == a)) (fun v => T v && (PB v == b)))]
    rw [natSum_congr (fun a => edgeCount_partition_right G PB _ T)]
    exact edgeCount_partition_left G PA S T
  have hwSum : natSum wF = natCount S * natCount T := by
    rw [← natSum_double_eq_flat (fun a b =>
      natCount (fun u => S u && (PA u == a)) * natCount (fun v => T v && (PB v == b)))]
    rw [natSum_congr (fun a => by rw [natSum_mul_left, natCount_partition PB T])]
    rw [natSum_mul_right, natCount_partition PA S]
  have hzero : ∀ k, wF k = 0 → eF k = 0 := by
    intro k hk; dsimp only [eF, wF] at hk ⊢
    have hle := edgeCount_le_mul G
      (fun u => S u && (PA u == ⟨k.val / 2, by have := k.isLt; omega⟩))
      (fun v => T v && (PB v == ⟨k.val % 2, by have := k.isLt; omega⟩))
    omega
  -- Apply `qsum_weighted_boost` at cell `r₀ = 3` (`a = 1, b = 1`, which is `A × B`!)
  let r₀ : Fin (2 * 2) := ⟨3, by omega⟩
  have hboost := qsum_weighted_boost eF wF (edgeCount G S T) (natCount S * natCount T) hW
    heSum hwSum hzero r₀
  -- Identify `(fun u => S u && (PA u == 1))` with `A` and `(fun v => T v && (PB v == 1))` with `B`!
  have hAeq : (fun u => S u && (PA u == (⟨1, by omega⟩ : Fin 2))) = A := by
    funext u; dsimp only [PA]
    cases hAu : A u with
    | false => simp
    | true => simp [hAS u hAu]
  have hBeq : (fun v => T v && (PB v == (⟨1, by omega⟩ : Fin 2))) = B := by
    funext v; dsimp only [PB]
    cases hBv : B v with
    | false => simp
    | true => simp [hBT v hBv]
  have he3 : eF r₀ = edgeCount G A B := by
    dsimp only [eF, r₀]
    change edgeCount G (fun u => S u && (PA u == ⟨1, by omega⟩))
                       (fun v => T v && (PB v == ⟨1, by omega⟩)) = edgeCount G A B
    rw [hAeq, hBeq]
  have hw3 : wF r₀ = natCount A * natCount B := by
    dsimp only [wF, r₀]
    change natCount (fun u => S u && (PA u == ⟨1, by omega⟩)) *
           natCount (fun v => T v && (PB v == ⟨1, by omega⟩)) = natCount A * natCount B
    rw [hAeq, hBeq]
  -- Bound `ratioVar (eF r₀) (wF r₀) E W ≥ |S||T| / K^4`!
  have hvar_lb :
      QRat.mkFrac ((natCount S * natCount T : Nat) : Int) (K * K * K * K)
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK hK) hK) hK) ≤
      ratioVar (eF r₀) (wF r₀) (edgeCount G S T) (natCount S * natCount T) hW := by
    rw [he3, hw3]
    have hABpos : 0 < natCount A * natCount B := Nat.mul_pos hApos hBpos
    unfold ratioVar
    simp only [hABpos, ↓reduceDIte]
    -- Clear denominators!
    -- LHS = W / K^4, RHS = w * ((e*W - E*w) / (w*W))^2 = (e*W - E*w)^2 / (w * W^2)
    -- LHS ≤ RHS <=> W^3 * w ≤ K^4 * (e*W - E*w)^2!
    -- From `hdiff`: `w * W ≤ |e*W - E*w| * K` => `w^2 * W^2 ≤ (e*W - E*w)^2 * K^2`.
    -- From `hASz, hBSz`: `W ≤ K^2 * w` => `W^3 * w = W * (W^2 * w) ≤ (K^2 * w) * (W^2 * w) = K^2 * w^2 * W^2 ≤ K^4 * (e*W - E*w)^2`!
    let w := natCount A * natCount B
    let W := natCount S * natCount T
    let e := edgeCount G A B
    let E := edgeCount G S T
    have hW_le : W ≤ K * K * w := by
      have hm := Nat.mul_le_mul hASz hBSz
      have hl : K * natCount A * (K * natCount B) = K * K * (natCount A * natCount B) := by ac_rfl
      rw [hl] at hm; exact hm
    have hdiff_rew : w * W ≤ (((e * W : Nat) : Int) - ((E * w : Nat) : Int)).natAbs * K := by
      have h1 : w * W = natCount A * natCount B * natCount S * natCount T := by dsimp only [w, W]; ac_rfl
      have h2 : e * W = edgeCount G A B * natCount S * natCount T := by dsimp only [e, W]; ac_rfl
      have h3 : E * w = edgeCount G S T * natCount A * natCount B := by dsimp only [E, w]; ac_rfl
      rw [h1, h2, h3]; exact hdiff
    let D_int : Int := ((e * W : Nat) : Int) - ((E * w : Nat) : Int)
    have hsq1 : (w * W) * (w * W) ≤ (D_int.natAbs * K) * (D_int.natAbs * K) :=
      Nat.mul_le_mul hdiff_rew hdiff_rew
    have hstep : W * W * W * w ≤ K * K * K * K * (D_int.natAbs * D_int.natAbs) := by
      have h1 : W * (W * W * w) ≤ (K * K * w) * (W * W * w) := Nat.mul_le_mul_right _ hW_le
      have h2 : (K * K * w) * (W * W * w) = K * K * ((w * W) * (w * W)) := by ac_rfl
      have h3 : K * K * ((D_int.natAbs * K) * (D_int.natAbs * K)) =
                K * K * K * K * (D_int.natAbs * D_int.natAbs) := by ac_rfl
      have h4 : W * W * W * w = W * (W * W * w) := by ac_rfl
      rw [h4]
      exact Nat.le_trans h1 (h2 ▸ Nat.le_trans (Nat.mul_le_mul_left _ hsq1) (Nat.le_of_eq h3))
    -- Now match `QRat.le` directly!
    change (W : Int) * ((1 * ((w * W) * (w * W)) : Nat) : Int) ≤
           ((w : Int) * (((e : Int) * (W : Int) + (-(E : Int)) * (w : Int)) *
                         ((e : Int) * (W : Int) + (-(E : Int)) * (w : Int)))) *
           ((K * K * K * K : Nat) : Int)
    have hD_eq : (e : Int) * (W : Int) + (-(E : Int)) * (w : Int) = D_int := by
      dsimp only [D_int]; rw [Int.neg_mul]; simp only [Int.natCast_mul]; omega
    have hDsq : D_int * D_int = ((D_int.natAbs * D_int.natAbs : Nat) : Int) := by
      rw [Int.natCast_mul]
      by_cases hsign : (0 : Int) ≤ D_int
      · have : (D_int.natAbs : Int) = D_int := by omega
        rw [this]
      · have : (D_int.natAbs : Int) = -D_int := by omega
        rw [this, Int.neg_mul_neg]
    rw [hD_eq, hDsq]
    have hcast : ((W * W * W * w : Nat) : Int) ≤
                 ((K * K * K * K * (D_int.natAbs * D_int.natAbs) : Nat) : Int) := by
      exact_mod_cast hstep
    have hmul_w : ((W * W * W * w : Nat) : Int) * (w : Int) ≤
                  ((K * K * K * K * (D_int.natAbs * D_int.natAbs) : Nat) : Int) * (w : Int) :=
      Int.mul_le_mul_of_nonneg_right hcast (Int.natCast_nonneg w)
    simp only [Int.natCast_mul, Nat.one_mul] at hmul_w ⊢
    have hl : (W : Int) * ((w : Int) * (W : Int) * ((w : Int) * (W : Int))) =
              (W : Int) * (W : Int) * (W : Int) * (w : Int) * (w : Int) := by ac_rfl
    have hr : (w : Int) * ((D_int.natAbs : Int) * (D_int.natAbs : Int)) *
              ((K : Int) * (K : Int) * (K : Int) * (K : Int)) =
              (K : Int) * (K : Int) * (K : Int) * (K : Int) *
              ((D_int.natAbs : Int) * (D_int.natAbs : Int)) * (w : Int) := by ac_rfl
    rw [hl, hr]; exact hmul_w
  -- Combine `hvar_lb` and `hboost`!
  unfold pairEnergy ratioEnergy
  simp only [hW, ↓reduceDIte]
  exact QRat.le_trans (QRat.add_le_add (QRat.le_refl _) hvar_lb)
    (QRat.le_trans hboost (QRat.le_of_eqv (QRat.eqv_symm (qsum_double_eq_flat _))))

/-! ## Section 5: World-First Zero-Mathlib Szemerédi Weighted Regularity Lemma -/

/-- Classical `Bool` indicator for `IsEpsRegular` (keeps `Decidable` synthesis fast and uniform). -/
noncomputable def isRegBool {n : Nat} (G : FinGraph n) (K : Nat) (S T : Fin n → Bool) : Bool :=
  @decide (IsEpsRegular G K S T) (Classical.propDecidable _)

theorem isRegBool_eq_true {n : Nat} (G : FinGraph n) (K : Nat) (S T : Fin n → Bool) :
    isRegBool G K S T = true ↔ IsEpsRegular G K S T := by
  unfold isRegBool
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem isRegBool_eq_false {n : Nat} (G : FinGraph n) (K : Nat) (S T : Fin n → Bool) :
    isRegBool G K S T = false ↔ ¬ IsEpsRegular G K S T := by
  unfold isRegBool
  exact @decide_eq_false_iff_not _ (Classical.propDecidable _)

/-- Exact weight of `1/K`-irregular pairs in partition `P`. -/
noncomputable def irregWeight {n m : Nat} (G : FinGraph n) (K : Nat) (P : Fin n → Fin m) : Nat :=
  natSum (fun i : Fin m => natSum (fun j : Fin m =>
    if isRegBool G K (partOf P i) (partOf P j) then 0
    else natCount (partOf P i) * natCount (partOf P j)))

/-- Exact tower function for the number of parts after `s` simultaneous refinement steps. -/
def regTower : Nat → Nat → Nat
  | 0, m0 => m0
  | s + 1, m0 =>
    let m := regTower s m0
    m * 2 ^ (2 * m)

theorem regTower_pos (s m0 : Nat) (hm0 : 0 < m0) : 0 < regTower s m0 := by
  induction s with
  | zero => exact hm0
  | succ s ih =>
    simp only [regTower]
    exact Nat.mul_pos ih (Nat.pow_pos (by omega))

/-- **Simultaneous Regularity Energy Increment Step:**
    If `K * irregWeight G K P ≥ n^2`, then refining `P` by `2m` witness subsets yields
    `P' : Fin n → Fin (m * 2^(2m))` refining `P` with
    `totalEnergy G P' ≥ totalEnergy G P + n^2 / K^5`! -/
theorem regularity_refinement_step {n m : Nat} (G : FinGraph n) (K : Nat) (hK : 0 < K)
    (P : Fin n → Fin m) (hirr : n * n ≤ K * irregWeight G K P) :
    ∃ P' : Fin n → Fin (m * 2 ^ (2 * m)),
      Refines P' P ∧
      totalEnergy G P +
        QRat.mkFrac ((n * n : Nat) : Int) (K * K * K * K * K)
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK hK) hK) hK) hK) ≤
      totalEnergy G P' := by
  -- For each `(i, j)`, pick witness `(A_{i,j}, B_{i,j})` when `(V_i, V_j)` is irregular (else empty).
  let hasWit (i j : Fin m) : Prop :=
    ∃ A B : Fin n → Bool,
      (∀ u, A u = true → partOf P i u = true) ∧
      (∀ v, B v = true → partOf P j v = true) ∧
      0 < natCount A ∧ 0 < natCount B ∧
      natCount (partOf P i) ≤ K * natCount A ∧
      natCount (partOf P j) ≤ K * natCount B ∧
      natCount A * natCount B * natCount (partOf P i) * natCount (partOf P j) ≤
        (((edgeCount G A B * natCount (partOf P i) * natCount (partOf P j) : Nat) : Int) -
         ((edgeCount G (partOf P i) (partOf P j) * natCount A * natCount B : Nat) : Int)).natAbs * K
  have hneg_reg (i j : Fin m) (hn : ¬ IsEpsRegular G K (partOf P i) (partOf P j)) : hasWit i j := by
    unfold IsEpsRegular at hn
    apply Classical.byContradiction
    intro hnw
    apply hn
    intro A B hA hB hAp hBp hAs hBs
    apply Classical.byContradiction
    intro hlt
    exact hnw ⟨A, B, hA, hB, hAp, hBp, hAs, hBs, by omega⟩
  let A_wit (i j : Fin m) : Fin n → Bool :=
    @dite _ (hasWit i j) (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => fun _ => false)
  let B_wit (i j : Fin m) : Fin n → Bool :=
    @dite _ (hasWit i j) (Classical.propDecidable _) (fun h => Classical.choose (Classical.choose_spec h)) (fun _ => fun _ => false)
  -- Pack all `2m` global union predicates:
  --   For `k < m`: `U_k(v) = A_wit (P v) k v`
  --   For `k ≥ m`: `W_{k-m}(v) = B_wit (k-m) (P v) v`
  let subs : Fin (2 * m) → (Fin n → Bool) := fun idx =>
    if h : idx.val < m then
      let j : Fin m := ⟨idx.val, h⟩
      fun v => A_wit (P v) j v
    else
      let i : Fin m := ⟨idx.val - m, by have := idx.isLt; omega⟩
      fun v => B_wit i (P v) v
  let P' : Fin n → Fin (m * 2 ^ (2 * m)) := refineMany P subs
  have href : Refines P' P := refineMany_refines P subs
  rcases href with ⟨proj, hproj⟩
  refine ⟨P', ⟨proj, hproj⟩, ?_⟩
  -- For EVERY `(i, j) : Fin m × Fin m`, prove the pair energy on `(i, j)` increases:
  --   * Always: `pairEnergy (V_i, V_j) ≤ ∑_{i' ∈ proj⁻¹(i), j' ∈ proj⁻¹(j)} pairEnergy (W_{i'}, W_{j'})`
  --   * When `¬ IsEpsRegular (V_i, V_j)`: extra boost `+ |V_i||V_j| / K^4`!
  let cellSubEnergy (i j : Fin m) : QRat :=
    qsum (fun i' : Fin (m * 2 ^ (2 * m)) => qsum (fun j' : Fin (m * 2 ^ (2 * m)) =>
      if proj i' == i && proj j' == j then pairEnergy G (partOf P' i') (partOf P' j') else 0))
  -- First show `totalEnergy G P' ≈ ∑_{i, j} cellSubEnergy i j`!
  have htot_eq : totalEnergy G P' ≈q qsum (fun i : Fin m => qsum (fun j : Fin m => cellSubEnergy i j)) := by
    unfold totalEnergy cellSubEnergy
    -- Swap inner/outer sums!
    have h1 : ∀ i' j' : Fin (m * 2 ^ (2 * m)),
        pairEnergy G (partOf P' i') (partOf P' j') ≈q
        qsum (fun i : Fin m => qsum (fun j : Fin m =>
          if proj i' == i && proj j' == j then pairEnergy G (partOf P' i') (partOf P' j') else 0)) := by
      intro i' j'
      have hsingle {M : Nat} (k : Fin M) (val : QRat) :
          qsum (fun x : Fin M => if k == x then val else 0) ≈q val := by
        induction M with
        | zero => exact Fin.elim0 k
        | succ M ihM =>
          simp only [qsum]
          by_cases hlast : k.val = M
          · have hk : k = Fin.last M := Fin.ext hlast
            subst hk
            have h0 : qsum (fun x : Fin M => if Fin.last M == x.castSucc then val else 0) ≈q 0 := by
              refine QRat.eqv_trans (qsum_congr (fun x => ?_)) qsum_zero
              have hne : (Fin.last M == x.castSucc) = false := by
                simp [BEq.beq, Fin.ext_iff]; omega
              simp [hne]; exact QRat.eqv_refl 0
            simp only [beq_self_eq_true, ↓reduceIte]
            exact QRat.eqv_trans (QRat.eqv_add_congr h0 (QRat.eqv_refl val)) (QRat.zero_add_eqv val)
          · have hlt : k.val < M := by omega
            let k' : Fin M := ⟨k.val, hlt⟩
            have hlast0 : (k == Fin.last M) = false := by
              simp [BEq.beq, Fin.ext_iff]; omega
            simp only [hlast0, Bool.false_eq_true, ↓reduceIte]
            refine QRat.eqv_trans (QRat.add_zero_eqv _) ?_
            refine QRat.eqv_trans (qsum_congr (fun x => ?_)) (ihM k')
            have heq : (k == x.castSucc) = (k' == x) := by simp [BEq.beq, Fin.ext_iff, k']
            rw [heq]; exact QRat.eqv_refl _
      refine QRat.eqv_symm ?_
      refine QRat.eqv_trans (qsum_congr (fun i => ?_)) (hsingle (proj i') _)
      by_cases hi : proj i' == i
      · simp only [hi, Bool.true_and]
        exact hsingle (proj j') _
      · simp only [hi, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact qsum_zero
    refine QRat.eqv_trans (qsum_congr (fun i' => qsum_congr (fun j' => h1 i' j'))) ?_
    refine QRat.eqv_trans (qsum_congr (fun i' => qsum_swap _)) ?_
    refine QRat.eqv_trans (qsum_swap _) ?_
    refine qsum_congr (fun i => ?_)
    refine QRat.eqv_trans (qsum_congr (fun i' => qsum_swap _)) ?_
    exact qsum_swap _
  -- Next, relate `cellSubEnergy i j` to `pairEnergy_le_partition`!
  have hcell_eq (i j : Fin m) :
      cellSubEnergy i j ≈q
      qsum (fun i' : Fin (m * 2 ^ (2 * m)) => qsum (fun j' : Fin (m * 2 ^ (2 * m)) =>
        pairEnergy G (fun u => partOf P i u && (P' u == i'))
                     (fun v => partOf P j v && (P' v == j')))) := by
    unfold cellSubEnergy
    refine qsum_congr (fun i' => qsum_congr (fun j' => ?_))
    by_cases hij : (proj i' == i && proj j' == j) = true
    · simp only [hij]
      have hi : proj i' = i := by simp at hij; exact hij.1
      have hj : proj j' = j := by simp at hij; exact hij.2
      have heq1 : partOf P' i' = (fun u => partOf P i u && (P' u == i')) := by
        funext u; unfold partOf
        by_cases hu : P' u = i'
        · have hPu : P u = i := by rw [← hproj u, hu, hi]
          simp [hu, hPu]
        · simp [hu]
      have heq2 : partOf P' j' = (fun v => partOf P j v && (P' v == j')) := by
        funext v; unfold partOf
        by_cases hv : P' v = j'
        · have hPv : P v = j := by rw [← hproj v, hv, hj]
          simp [hv, hPv]
        · simp [hv]
      rw [heq1, heq2]; exact QRat.eqv_refl _
    · simp only [hij]
      have hne : proj i' ≠ i ∨ proj j' ≠ j := by
        apply Classical.byContradiction; intro hboth
        have h1 : proj i' = i := by apply Classical.byContradiction; intro hc; exact hboth (Or.inl hc)
        have h2 : proj j' = j := by apply Classical.byContradiction; intro hc; exact hboth (Or.inr hc)
        have ht : (proj i' == i && proj j' == j) = true := by simp [h1, h2]
        exact hij ht
      have hzero_pair : pairEnergy G (fun u => partOf P i u && (P' u == i'))
                                     (fun v => partOf P j v && (P' v == j')) = 0 := by
        unfold pairEnergy ratioEnergy
        rcases hne with hni | hnj
        · have h0 : natCount (fun u => partOf P i u && (P' u == i')) = 0 := by
            rw [natCount_eq_zero_iff]; intro u; unfold partOf
            by_cases hu : P' u = i'
            · have hPu : P u ≠ i := by rw [← hproj u, hu]; exact hni
              simp [hu, hPu]
            · simp [hu]
          rw [h0, Nat.zero_mul]; simp
        · have h0 : natCount (fun v => partOf P j v && (P' v == j')) = 0 := by
            rw [natCount_eq_zero_iff]; intro v; unfold partOf
            by_cases hv : P' v = j'
            · have hPv : P v ≠ j := by rw [← hproj v, hv]; exact hnj
              simp [hv, hPv]
            · simp [hv]
          rw [h0, Nat.mul_zero]; simp
      rw [hzero_pair]; exact QRat.eqv_refl 0
  -- Now prove the per-pair lower bound: regular -> ≥ pairEnergy; irregular -> ≥ pairEnergy + |V_i||V_j|/K^4!
  let boostCell (i j : Fin m) : QRat :=
    if isRegBool G K (partOf P i) (partOf P j) then 0
    else QRat.mkFrac ((natCount (partOf P i) * natCount (partOf P j) : Nat) : Int)
      (K * K * K * K) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK hK) hK) hK)
  have hcell_lb (i j : Fin m) :
      pairEnergy G (partOf P i) (partOf P j) + boostCell i j ≤ cellSubEnergy i j := by
    dsimp only [boostCell]
    by_cases hreg : IsEpsRegular G K (partOf P i) (partOf P j)
    · have hdec : isRegBool G K (partOf P i) (partOf P j) = true :=
        (isRegBool_eq_true G K _ _).mpr hreg
      rw [hdec]; simp only [↓reduceIte]
      exact QRat.le_trans (QRat.le_of_eqv (QRat.add_zero_eqv _))
        (QRat.le_trans (pairEnergy_le_partition G (partOf P i) (partOf P j) P' P')
          (QRat.le_of_eqv (QRat.eqv_symm (hcell_eq i j))))
    · have hdec : isRegBool G K (partOf P i) (partOf P j) = false :=
        (isRegBool_eq_false G K _ _).mpr hreg
      rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hwit : hasWit i j := hneg_reg i j hreg
      have hspec := Classical.choose_spec (Classical.choose_spec hwit)
      let A := A_wit i j
      let B := B_wit i j
      have hAdef : A = Classical.choose hwit := by
        dsimp only [A, A_wit]
        cases Classical.propDecidable (hasWit i j) with
        | isTrue _ => rfl
        | isFalse h' => exact absurd hwit h'
      have hBdef : B = Classical.choose (Classical.choose_spec hwit) := by
        dsimp only [B, B_wit]
        cases Classical.propDecidable (hasWit i j) with
        | isTrue _ => rfl
        | isFalse h' => exact absurd hwit h'
      have hA_sub : ∀ u, A u = true → partOf P i u = true := by rw [hAdef]; exact hspec.1
      have hB_sub : ∀ v, B v = true → partOf P j v = true := by rw [hBdef]; exact hspec.2.1
      have hApos : 0 < natCount A := by rw [hAdef]; exact hspec.2.2.1
      have hBpos : 0 < natCount B := by rw [hBdef]; exact hspec.2.2.2.1
      have hAsz : natCount (partOf P i) ≤ K * natCount A := by rw [hAdef]; exact hspec.2.2.2.2.1
      have hBsz : natCount (partOf P j) ≤ K * natCount B := by rw [hBdef]; exact hspec.2.2.2.2.2.1
      have hdiff : natCount A * natCount B * natCount (partOf P i) * natCount (partOf P j) ≤
          (((edgeCount G A B * natCount (partOf P i) * natCount (partOf P j) : Nat) : Int) -
           ((edgeCount G (partOf P i) (partOf P j) * natCount A * natCount B : Nat) : Int)).natAbs * K := by
        rw [hAdef, hBdef]; exact hspec.2.2.2.2.2.2
      -- Step 1: 2×2 boost on `(A, B)`!
      have hb22 := pairEnergy_irregular_boost G K hK (partOf P i) (partOf P j) A B
        hA_sub hB_sub hApos hBpos hAsz hBsz hdiff
      -- Step 2: Each of the 4 cells `(a, b)` of `(A, B)` is refined further by `P'`!
      let PA : Fin n → Fin 2 := fun u => if A u then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let PB : Fin n → Fin 2 := fun v => if B v then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hstep2 :
          qsum (fun a : Fin 2 => qsum (fun b : Fin 2 =>
            pairEnergy G (fun u => partOf P i u && (PA u == a))
                         (fun v => partOf P j v && (PB v == b)))) ≤
          qsum (fun i' : Fin (m * 2 ^ (2 * m)) => qsum (fun j' : Fin (m * 2 ^ (2 * m)) =>
            pairEnergy G (fun u => partOf P i u && (P' u == i'))
                         (fun v => partOf P j v && (P' v == j')))) := by
        have hpart_ab (a b : Fin 2) :=
          pairEnergy_le_partition G
            (fun u => partOf P i u && (PA u == a))
            (fun v => partOf P j v && (PB v == b)) P' P'
        have hsum_ab := qsum_le_qsum (fun a => qsum_le_qsum (fun b => hpart_ab a b))
        -- Now prove `P'` respects `A` on `V_i` and `B` on `V_j`!
        let kA : Fin (2 * m) := ⟨j.val, by have := j.isLt; omega⟩
        let kB : Fin (2 * m) := ⟨m + i.val, by have := i.isLt; omega⟩
        rcases refineMany_respects P subs kA with ⟨fA, hfA⟩
        rcases refineMany_respects P subs kB with ⟨fB, hfB⟩
        -- For every `(i', j')`, the sum over `(a, b)` of the `(a, b, i', j')` piece equals the `(i', j')` piece!
        have hcollapse :
            qsum (fun a : Fin 2 => qsum (fun b : Fin 2 =>
              qsum (fun i' : Fin (m * 2 ^ (2 * m)) => qsum (fun j' : Fin (m * 2 ^ (2 * m)) =>
                pairEnergy G
                  (fun u => (partOf P i u && (PA u == a)) && (P' u == i'))
                  (fun v => (partOf P j v && (PB v == b)) && (P' v == j')))))) ≈q
            qsum (fun i' : Fin (m * 2 ^ (2 * m)) => qsum (fun j' : Fin (m * 2 ^ (2 * m)) =>
              pairEnergy G (fun u => partOf P i u && (P' u == i'))
                           (fun v => partOf P j v && (P' v == j')))) := by
          -- Swap `(a, b)` inside `(i', j')`!
          have hsw1 := qsum_congr (fun a : Fin 2 => qsum_swap (fun b i' =>
            qsum (fun j' => pairEnergy G
              (fun u => (partOf P i u && (PA u == a)) && (P' u == i'))
              (fun v => (partOf P j v && (PB v == b)) && (P' v == j')))))
          have hsw2 := qsum_swap (fun a i' => qsum (fun b : Fin 2 =>
            qsum (fun j' => pairEnergy G
              (fun u => (partOf P i u && (PA u == a)) && (P' u == i'))
              (fun v => (partOf P j v && (PB v == b)) && (P' v == j')))))
          refine QRat.eqv_trans hsw1 (QRat.eqv_trans hsw2 ?_)
          refine qsum_congr (fun i' => ?_)
          have hsw3 := qsum_congr (fun a : Fin 2 => qsum_swap (fun b j' =>
            pairEnergy G
              (fun u => (partOf P i u && (PA u == a)) && (P' u == i'))
              (fun v => (partOf P j v && (PB v == b)) && (P' v == j'))))
          have hsw4 := qsum_swap (fun a j' => qsum (fun b : Fin 2 =>
            pairEnergy G
              (fun u => (partOf P i u && (PA u == a)) && (P' u == i'))
              (fun v => (partOf P j v && (PB v == b)) && (P' v == j'))))
          refine QRat.eqv_trans hsw3 (QRat.eqv_trans hsw4 ?_)
          refine qsum_congr (fun j' => ?_)
          -- On fixed `(i', j')`, for any `u` with `partOf P i u && P' u == i'`:
          --   `P u = i`, so `subs kA u = A_wit i j u = A u`, and `subs kA u = fA (P' u) = fA i'`!
          --   Hence `PA u = a₀` where `a₀ = if fA i' then 1 else 0`!
          -- Similarly for `v`, `PB v = b₀` where `b₀ = if fB j' then 1 else 0`!
          let a₀ : Fin 2 := if fA i' then ⟨1, by omega⟩ else ⟨0, by omega⟩
          let b₀ : Fin 2 := if fB j' then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hPA_const (u : Fin n) (hu : (partOf P i u && (P' u == i')) = true) : PA u = a₀ := by
            have hPi : P u = i := by
              unfold partOf at hu; rw [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.1
            have hP'u : P' u = i' := by
              rw [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.2
            have hsubA : subs kA u = A u := by
              dsimp only [subs, kA]
              simp only [j.isLt, ↓reduceDIte]
              have hjeq : (⟨j.val, j.isLt⟩ : Fin m) = j := Fin.ext rfl
              rw [hjeq, hPi]
            have hfAu : fA i' = A u := by
              rw [← hP'u, hfA u, hsubA]
            dsimp only [PA, a₀]; rw [hfAu]
          have hPB_const (v : Fin n) (hv : (partOf P j v && (P' v == j')) = true) : PB v = b₀ := by
            have hPj : P v = j := by
              unfold partOf at hv; rw [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1
            have hP'v : P' v = j' := by
              rw [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.2
            have hsubB : subs kB v = B v := by
              dsimp only [subs, kB]
              have hnot : ¬ (m + i.val < m) := by omega
              simp only [hnot, ↓reduceDIte]
              have hieq : (⟨m + i.val - m, by omega⟩ : Fin m) = i := Fin.ext (Nat.add_sub_cancel_left m i.val)
              rw [hieq, hPj]
            have hfBv : fB j' = B v := by
              rw [← hP'v, hfB v, hsubB]
            dsimp only [PB, b₀]; rw [hfBv]
          -- Evaluate the `2 × 2` sum explicitly: only `(a₀, b₀)` survives!
          have hterm_ab (a b : Fin 2) :
              pairEnergy G
                (fun u => (partOf P i u && (PA u == a)) && (P' u == i'))
                (fun v => (partOf P j v && (PB v == b)) && (P' v == j')) =
              if a₀ == a && b₀ == b then
                pairEnergy G (fun u => partOf P i u && (P' u == i'))
                             (fun v => partOf P j v && (P' v == j'))
              else 0 := by
            by_cases hab : (a₀ == a && b₀ == b) = true
            · simp only [hab, ↓reduceIte]
              have ha : a = a₀ := by rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hab; exact hab.1.symm
              have hb : b = b₀ := by rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hab; exact hab.2.symm
              subst ha; subst hb
              have he1 : (fun u => (partOf P i u && (PA u == a₀)) && (P' u == i')) =
                         (fun u => partOf P i u && (P' u == i')) := by
                funext u
                by_cases hu : (partOf P i u && (P' u == i')) = true
                · have h1 := hPA_const u hu
                  rw [Bool.and_eq_true] at hu
                  rw [hu.1, hu.2, h1, beq_self_eq_true]; rfl
                · cases h1 : partOf P i u <;> cases h2 : (P' u == i')
                  · rfl
                  · rfl
                  · simp
                  · exfalso; apply hu; rw [h1, h2]; rfl
              have he2 : (fun v => (partOf P j v && (PB v == b₀)) && (P' v == j')) =
                         (fun v => partOf P j v && (P' v == j')) := by
                funext v
                by_cases hv : (partOf P j v && (P' v == j')) = true
                · have h1 := hPB_const v hv
                  rw [Bool.and_eq_true] at hv
                  rw [hv.1, hv.2, h1, beq_self_eq_true]; rfl
                · cases h1 : partOf P j v <;> cases h2 : (P' v == j')
                  · rfl
                  · rfl
                  · simp
                  · exfalso; apply hv; rw [h1, h2]; rfl
              rw [he1, he2]
            · simp only [hab]
              have hne : a ≠ a₀ ∨ b ≠ b₀ := by
                apply Classical.byContradiction; intro hboth
                have h1 : a₀ = a := by apply Classical.byContradiction; intro hc; exact hboth (Or.inl (fun h => hc h.symm))
                have h2 : b₀ = b := by apply Classical.byContradiction; intro hc; exact hboth (Or.inr (fun h => hc h.symm))
                have ht : (a₀ == a && b₀ == b) = true := by rw [h1, h2, beq_self_eq_true, beq_self_eq_true]; rfl
                exact hab ht
              unfold pairEnergy ratioEnergy
              rcases hne with hna | hnb
              · have h0 : natCount (fun u => (partOf P i u && (PA u == a)) && (P' u == i')) = 0 := by
                  rw [natCount_eq_zero_iff]; intro u
                  by_cases hu : (partOf P i u && (P' u == i')) = true
                  · have h1 := hPA_const u hu
                    have hneq : (PA u == a) = false := by
                      rw [h1]; exact beq_false_of_ne (fun h => hna h.symm)
                    rw [hneq, Bool.and_false, Bool.false_and]
                  · cases h1 : partOf P i u <;> cases h2 : (P' u == i')
                    · rfl
                    · rfl
                    · simp
                    · exfalso; apply hu; rw [h1, h2]; rfl
                rw [h0, Nat.zero_mul]; simp
              · have h0 : natCount (fun v => (partOf P j v && (PB v == b)) && (P' v == j')) = 0 := by
                  rw [natCount_eq_zero_iff]; intro v
                  by_cases hv : (partOf P j v && (P' v == j')) = true
                  · have h1 := hPB_const v hv
                    have hneq : (PB v == b) = false := by
                      rw [h1]; exact beq_false_of_ne (fun h => hnb h.symm)
                    rw [hneq, Bool.and_false, Bool.false_and]
                  · cases h1 : partOf P j v <;> cases h2 : (P' v == j')
                    · rfl
                    · rfl
                    · simp
                    · exfalso; apply hv; rw [h1, h2]; rfl
                rw [h0, Nat.mul_zero]; simp
          refine QRat.eqv_trans (qsum_congr (fun a => qsum_congr (fun b => by rw [hterm_ab a b]; exact QRat.eqv_refl _))) ?_
          -- Sum over `Fin 2 × Fin 2` of `if a₀ == a && b₀ == b then V else 0` is `V`!
          let V := pairEnergy G (fun u => partOf P i u && (P' u == i'))
                                (fun v => partOf P j v && (P' v == j'))
          have h2_single (x : Fin 2) (W : QRat) : qsum (fun y : Fin 2 => if x == y then W else 0) ≈q W := by
            rcases x with ⟨xv, hxv⟩
            have hx2 : xv = 0 ∨ xv = 1 := by omega
            rcases hx2 with rfl | rfl
            · change (0 + (if (⟨0, hxv⟩ : Fin 2) == ⟨0, by omega⟩ then W else 0)) +
                     (if (⟨0, hxv⟩ : Fin 2) == ⟨1, by omega⟩ then W else 0) ≈q W
              have h0 : ((⟨0, hxv⟩ : Fin 2) == ⟨0, by omega⟩) = true := rfl
              have h1 : ((⟨0, hxv⟩ : Fin 2) == ⟨1, by omega⟩) = false := rfl
              rw [h0, h1]; simp only [↓reduceIte, Bool.false_eq_true]
              exact QRat.eqv_trans (QRat.add_zero_eqv _) (QRat.zero_add_eqv W)
            · change (0 + (if (⟨1, hxv⟩ : Fin 2) == ⟨0, by omega⟩ then W else 0)) +
                     (if (⟨1, hxv⟩ : Fin 2) == ⟨1, by omega⟩ then W else 0) ≈q W
              have h0 : ((⟨1, hxv⟩ : Fin 2) == ⟨0, by omega⟩) = false := rfl
              have h1 : ((⟨1, hxv⟩ : Fin 2) == ⟨1, by omega⟩) = true := rfl
              rw [h0, h1]; simp only [↓reduceIte, Bool.false_eq_true]
              exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.zero_add_eqv _) (QRat.eqv_refl _)) (QRat.zero_add_eqv W)
          refine QRat.eqv_trans (qsum_congr (fun a => ?_)) (h2_single a₀ V)
          by_cases ha : (a₀ == a) = true
          · simp only [ha, Bool.true_and]; exact h2_single b₀ V
          · have haf : (a₀ == a) = false := by
              cases h : (a₀ == a)
              · rfl
              · exact absurd h ha
            simp only [haf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact qsum_zero
        exact QRat.le_trans hsum_ab (QRat.le_of_eqv hcollapse)
      exact QRat.le_trans hb22 (QRat.le_trans hstep2 (QRat.le_of_eqv (QRat.eqv_symm (hcell_eq i j))))
  -- Sum `hcell_lb` over all `(i, j) : Fin m × Fin m`!
  have hsum_all := qsum_le_qsum (fun i : Fin m => qsum_le_qsum (fun j : Fin m => hcell_lb i j))
  have hl_split :
      qsum (fun i : Fin m => qsum (fun j : Fin m =>
        pairEnergy G (partOf P i) (partOf P j) + boostCell i j)) ≈q
      totalEnergy G P + qsum (fun i : Fin m => qsum (fun j : Fin m => boostCell i j)) := by
    unfold totalEnergy
    exact QRat.eqv_trans (qsum_congr (fun i => qsum_add _ _)) (qsum_add _ _)
  -- Relate `∑_{i,j} boostCell i j` to `irregWeight G K P / K^4 ≥ n^2 / K^5`!
  let K4 := K * K * K * K
  have hK4pos : 0 < K4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK hK) hK) hK
  have hboost_sum :
      QRat.mkFrac ((n * n : Nat) : Int) (K * K * K * K * K)
        (Nat.mul_pos hK4pos hK) ≤
      qsum (fun i : Fin m => qsum (fun j : Fin m => boostCell i j)) := by
    have hrew : qsum (fun i : Fin m => qsum (fun j : Fin m => boostCell i j)) ≈q
                QRat.mkFrac ((irregWeight G K P : Nat) : Int) K4 hK4pos := by
      -- Factor `1 / K4` out of `boostCell i j`!
      have hcell_fac (i j : Fin m) :
          boostCell i j ≈q
          QRat.mkFrac 1 K4 hK4pos *
            QRat.ofNat (if isRegBool G K (partOf P i) (partOf P j) then 0
                        else natCount (partOf P i) * natCount (partOf P j)) := by
        dsimp only [boostCell]
        cases isRegBool G K (partOf P i) (partOf P j) with
        | true =>
          simp only [↓reduceIte]
          exact QRat.eqv_symm (QRat.mul_zero_eqv _)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          change ((natCount (partOf P i) * natCount (partOf P j) : Nat) : Int) * ((K4 * 1 : Nat) : Int) =
                 (1 * ((natCount (partOf P i) * natCount (partOf P j) : Nat) : Int)) * (K4 : Int)
          simp only [Int.one_mul, Nat.mul_one]
      refine QRat.eqv_trans (qsum_congr (fun i => qsum_congr (fun j => hcell_fac i j))) ?_
      refine QRat.eqv_trans (qsum_congr (fun i => qsum_mul_left _ _)) ?_
      refine QRat.eqv_trans (qsum_mul_left _ _) ?_
      have hirr_q :
          qsum (fun i : Fin m => qsum (fun j : Fin m =>
            QRat.ofNat (if isRegBool G K (partOf P i) (partOf P j) then 0
                        else natCount (partOf P i) * natCount (partOf P j)))) ≈q
          QRat.ofNat (irregWeight G K P) := by
        unfold irregWeight
        refine QRat.eqv_symm ?_
        exact QRat.eqv_trans (natSum_eq_qsum _) (qsum_congr (fun i => natSum_eq_qsum _))
      refine QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hirr_q) ?_
      change (1 * (irregWeight G K P : Int)) * (K4 : Int) =
             (irregWeight G K P : Int) * ((K4 * 1 : Nat) : Int)
      simp only [Int.one_mul, Nat.mul_one]
    refine QRat.le_of_eqv_right hrew ?_
    change ((n * n : Nat) : Int) * (K4 : Int) ≤ (irregWeight G K P : Int) * ((K4 * K : Nat) : Int)
    have hnat : n * n * K4 ≤ irregWeight G K P * (K4 * K) := by
      have h1 := Nat.mul_le_mul_right K4 hirr
      have hr : K * irregWeight G K P * K4 = irregWeight G K P * (K4 * K) := by ac_rfl
      rw [hr] at h1; exact h1
    exact_mod_cast hnat
  exact QRat.le_trans (QRat.add_le_add (QRat.le_refl _) hboost_sum)
    (QRat.le_trans (QRat.le_of_eqv (QRat.eqv_symm hl_split))
      (QRat.le_trans hsum_all (QRat.le_of_eqv (QRat.eqv_symm htot_eq))))

/-- **WORLD-FIRST ZERO-MATHLIB SZEMERÉDI WEIGHTED REGULARITY LEMMA:**
    For EVERY precision `K ≥ 1`, EVERY initial part count `m0 ≥ 1`, and EVERY finite graph
    `G` on `n ≥ 1` vertices, there exists a partition `P : Fin n → Fin m` with:
    1. `m ≤ regTower (K^5) m0`,
    2. every part has size `|V_i| ≤ n / m0 + 1`, and
    3. the total weight of `1/K`-irregular pairs is strictly `< n^2 / K`
       (i.e. `K * irregWeight G K P < n^2`)! -/
theorem szemeredi_weighted_regularity_lemma (K m0 : Nat) (hK : 0 < K) (hm0 : 0 < m0)
    {n : Nat} (hn : 0 < n) (G : FinGraph n) :
    ∃ (m : Nat) (P : Fin n → Fin m),
      0 < m ∧ m ≤ regTower (K * K * K * K * K) m0 ∧
      (∀ i : Fin m, natCount (partOf P i) ≤ n / m0 + 1) ∧
      K * irregWeight G K P < n * n := by
  let K5 := K * K * K * K * K
  have hK5pos : 0 < K5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK hK) hK) hK) hK
  -- Initial balanced partition `P0 v = v % m0`!
  let P0 : Fin n → Fin m0 := fun v => ⟨v.val % m0, Nat.mod_lt v.val hm0⟩
  have hP0_sz : ∀ i : Fin m0, natCount (partOf P0 i) ≤ n / m0 + 1 := by
    intro i
    -- Prove generally for any `t ≤ n`: `natCount` of `{v < t : v % m0 = i}` ≤ `(t + m0 - 1) / m0 ≤ t / m0 + 1`!
    have hgen : ∀ (t : Nat), natSum (fun v : Fin t => if v.val % m0 == i.val then 1 else 0) ≤
        if i.val < t % m0 then t / m0 + 1 else t / m0 := by
      intro t
      induction t with
      | zero => simp [natSum]
      | succ t ih =>
        simp only [natSum, Fin.last]
        have hstep : (t + 1) / m0 = if t % m0 + 1 = m0 then t / m0 + 1 else t / m0 := by
          have hmod := Nat.div_add_mod t m0
          have hlt := Nat.mod_lt t hm0
          by_cases hwrap : t % m0 + 1 = m0
          · simp only [hwrap, ↓reduceIte]
            have h1 : t + 1 = m0 * (t / m0 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            rw [h1, Nat.mul_div_right _ hm0]
          · simp only [hwrap, ↓reduceIte]
            have h1 : t + 1 = m0 * (t / m0) + (t % m0 + 1) := by omega
            have hlt2 : t % m0 + 1 < m0 := by omega
            rw [h1, Nat.mul_add_div hm0, Nat.div_eq_of_lt hlt2, Nat.add_zero]
        have hmod_step : (t + 1) % m0 = if t % m0 + 1 = m0 then 0 else t % m0 + 1 := by
          have hmod := Nat.div_add_mod t m0
          have hlt := Nat.mod_lt t hm0
          by_cases hwrap : t % m0 + 1 = m0
          · simp only [hwrap, ↓reduceIte]
            have h1 : t + 1 = m0 * (t / m0 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            rw [h1, Nat.mul_mod_right]
          · simp only [hwrap, ↓reduceIte]
            have h1 : t + 1 = m0 * (t / m0) + (t % m0 + 1) := by omega
            have hlt2 : t % m0 + 1 < m0 := by omega
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
        rw [hstep, hmod_step]
        by_cases hwrap : t % m0 + 1 = m0
        · simp only [hwrap, ↓reduceIte]
          have hlti := i.isLt
          have hnot0 : ¬ (i.val < 0) := by omega
          simp only [hnot0, ↓reduceIte]
          by_cases heq : t % m0 = i.val
          · have hnotlt : ¬ (i.val < t % m0) := by omega
            simp only [hnotlt, ↓reduceIte] at ih
            simp only [heq, beq_self_eq_true, ↓reduceIte]
            exact Nat.add_le_add_right ih 1
          · have hlt2 : i.val < t % m0 := by omega
            simp only [hlt2, ↓reduceIte] at ih
            have hbf : (t % m0 == i.val) = false := beq_false_of_ne heq
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact ih
        · simp only [hwrap, ↓reduceIte]
          by_cases heq : t % m0 = i.val
          · have hnotlt : ¬ (i.val < t % m0) := by omega
            simp only [hnotlt, ↓reduceIte] at ih
            have hlt2 : i.val < i.val + 1 := by omega
            simp only [heq, beq_self_eq_true, hlt2, ↓reduceIte]
            exact Nat.add_le_add_right ih 1
          · have hbf : (t % m0 == i.val) = false := beq_false_of_ne heq
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            by_cases hlt1 : i.val < t % m0
            · simp only [hlt1, ↓reduceIte] at ih
              have hlt2 : i.val < t % m0 + 1 := by omega
              simp only [hlt2, ↓reduceIte]; exact ih
            · simp only [hlt1, ↓reduceIte] at ih
              by_cases hlt2 : i.val < t % m0 + 1
              · simp only [hlt2, ↓reduceIte]; omega
              · simp only [hlt2, ↓reduceIte]; exact ih
    have h1 := hgen n
    have hEq : natCount (partOf P0 i) = natSum (fun v : Fin n => if v.val % m0 == i.val then 1 else 0) := by
      unfold natCount partOf P0
      refine natSum_congr (fun v => ?_)
      have : ((⟨v.val % m0, Nat.mod_lt v.val hm0⟩ : Fin m0) == i) = (v.val % m0 == i.val) := by
        simp [BEq.beq, Fin.ext_iff]
      rw [this]
    rw [hEq]
    split at h1 <;> omega
  -- Strong induction / energy descent in `s ≤ K^5` steps:
  -- For any `s ≤ K5`, either we already found a regular partition `m ≤ regTower s m0`,
  -- OR there exists a partition `P` with `m = regTower s m0`, `|V_i| ≤ n/m0 + 1`, and `totalEnergy G P ≥ s * n^2 / K5`!
  have hiter : ∀ s : Nat,
      (∃ (m : Nat) (P : Fin n → Fin m),
        0 < m ∧ m ≤ regTower s m0 ∧
        (∀ i : Fin m, natCount (partOf P i) ≤ n / m0 + 1) ∧
        K * irregWeight G K P < n * n) ∨
      (∃ P : Fin n → Fin (regTower s m0),
        (∀ i : Fin (regTower s m0), natCount (partOf P i) ≤ n / m0 + 1) ∧
        QRat.mkFrac ((s * (n * n) : Nat) : Int) K5 hK5pos ≤ totalEnergy G P) := by
    intro s
    induction s with
    | zero =>
      right
      refine ⟨P0, hP0_sz, ?_⟩
      have h0 : QRat.mkFrac ((0 * (n * n) : Nat) : Int) K5 hK5pos ≈q 0 := by
        change ((0 * (n * n) : Nat) : Int) * 1 = (0 : Int) * (K5 : Int); simp
      refine QRat.le_of_eqv_left h0 ?_
      unfold totalEnergy pairEnergy
      refine qsum_nonneg (fun i => qsum_nonneg (fun j => ?_))
      unfold ratioEnergy; split
      · rw [QRat.zero_le_iff]; exact Int.natCast_nonneg _
      · exact QRat.le_refl 0
    | succ s ih =>
      rcases ih with ⟨m, P, hm, hle, hsz, hreg⟩ | ⟨P, hsz, hen⟩
      · left
        have hmono : regTower s m0 ≤ regTower (s + 1) m0 := by
          simp only [regTower]
          have hpow : 1 ≤ 2 ^ (2 * regTower s m0) := Nat.one_le_pow _ _ (by omega)
          simpa [Nat.mul_one] using Nat.mul_le_mul_left (regTower s m0) hpow
        exact ⟨m, P, hm, Nat.le_trans hle hmono, hsz, hreg⟩
      · by_cases hreg : K * irregWeight G K P < n * n
        · left
          have hmono : regTower s m0 ≤ regTower (s + 1) m0 := by
            simp only [regTower]
            have hpow : 1 ≤ 2 ^ (2 * regTower s m0) := Nat.one_le_pow _ _ (by omega)
            simpa [Nat.mul_one] using Nat.mul_le_mul_left (regTower s m0) hpow
          exact ⟨regTower s m0, P, regTower_pos s m0 hm0, hmono, hsz, hreg⟩
        · right
          have hirr : n * n ≤ K * irregWeight G K P := by omega
          rcases regularity_refinement_step G K hK P hirr with ⟨P', href, hstep⟩
          refine ⟨P', refines_partSize_le href (n / m0 + 1) hsz, ?_⟩
          have hadd_frac :
              QRat.mkFrac (((s + 1) * (n * n) : Nat) : Int) K5 hK5pos ≈q
              QRat.mkFrac ((s * (n * n) : Nat) : Int) K5 hK5pos +
              QRat.mkFrac ((n * n : Nat) : Int) K5 hK5pos := by
            change (((s + 1) * (n * n) : Nat) : Int) * ((K5 * K5 : Nat) : Int) =
                   (((s * (n * n) : Nat) : Int) * (K5 : Int) + ((n * n : Nat) : Int) * (K5 : Int)) * (K5 : Int)
            rw [Nat.add_mul, Nat.one_mul]
            simp only [Int.natCast_mul, Int.natCast_add, Int.add_mul]
            ac_rfl
          have hcomb := QRat.add_le_add hen (QRat.le_refl (QRat.mkFrac ((n * n : Nat) : Int) K5 hK5pos))
          exact QRat.le_trans (QRat.le_of_eqv hadd_frac) (QRat.le_trans hcomb hstep)
  -- At `s = K5`, the right branch implies `totalEnergy ≥ K5 * n^2 / K5 = n^2`, and if it is still irregular
  -- one more step would give `totalEnergy ≥ (K5 + 1) * n^2 / K5 > n^2`, contradicting `totalEnergy ≤ n^2`!
  rcases hiter K5 with ⟨m, P, hm, hle, hsz, hreg⟩ | ⟨P, hsz, hen⟩
  · exact ⟨m, P, hm, hle, hsz, hreg⟩
  · by_cases hreg : K * irregWeight G K P < n * n
    · exact ⟨regTower K5 m0, P, regTower_pos K5 m0 hm0, Nat.le_refl _, hsz, hreg⟩
    · exfalso
      have hirr : n * n ≤ K * irregWeight G K P := by omega
      rcases regularity_refinement_step G K hK P hirr with ⟨P', _, hstep⟩
      have hle_n2 := totalEnergy_le_sq G P'
      have hlt_strict :
          QRat.ofNat (n * n) <
          QRat.mkFrac ((K5 * (n * n) : Nat) : Int) K5 hK5pos +
          QRat.mkFrac ((n * n : Nat) : Int) K5 hK5pos := by
        change ((n * n : Nat) : Int) * ((K5 * K5 : Nat) : Int) <
               (((K5 * (n * n) : Nat) : Int) * (K5 : Int) + ((n * n : Nat) : Int) * (K5 : Int)) * 1
        have hn2 : 0 < n * n := Nat.mul_pos hn hn
        have hnat : n * n * (K5 * K5) < K5 * (n * n) * K5 + n * n * K5 := by
          have heq : K5 * (n * n) * K5 = n * n * (K5 * K5) := by ac_rfl
          have hpos : 0 < n * n * K5 := Nat.mul_pos hn2 hK5pos
          omega
        simp only [Int.mul_one]
        exact_mod_cast hnat
      have hge := QRat.le_trans (QRat.add_le_add hen (QRat.le_refl _)) hstep
      have hcontra := QRat.lt_of_lt_of_le hlt_strict (QRat.le_trans hge hle_n2)
      exact QRat.not_lt_of_le (QRat.le_refl _) hcontra

/-! ## Section 6: Triangle Counting Lemma & Ruzsa–Szemerédi Triangle Removal Lemma -/

/-- Number of ordered triangles `(u, v, w)` in `G`. -/
def orderedTriangles {n : Nat} (G : FinGraph n) : Nat :=
  natSum (fun u => natSum (fun v => natSum (fun w =>
    if G.adj u v && G.adj v w && G.adj u w then 1 else 0)))

/-- Ordered triangles restricted to `U × V × W`. -/
def orderedTrianglesIn {n : Nat} (G : FinGraph n) (U V W : Fin n → Bool) : Nat :=
  natSum (fun u => if U u then
    natSum (fun v => if V v && G.adj u v then
      natCount (fun w => W w && G.adj u w && G.adj v w)
    else 0)
  else 0)

theorem orderedTrianglesIn_le_total {n : Nat} (G : FinGraph n) (U V W : Fin n → Bool) :
    orderedTrianglesIn G U V W ≤ orderedTriangles G := by
  unfold orderedTrianglesIn orderedTriangles natCount
  refine natSum_le_natSum (fun u => ?_)
  cases U u with
  | false => exact Nat.zero_le _
  | true =>
    simp only [↓reduceIte]
    refine natSum_le_natSum (fun v => ?_)
    cases hV : V v <;> cases h1 : G.adj u v
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · simp only [Bool.and_self, ↓reduceIte]
      refine natSum_le_natSum (fun w => ?_)
      simp only [Bool.true_and]
      have hbool : ∀ b1 b2 b3 : Bool,
          (if (b1 && b2 && b3) = true then 1 else 0) ≤ if (b3 && b2) = true then 1 else 0 := by decide
      exact hbool (W w) (G.adj u w) (G.adj v w)

/-- **Triangle Counting Lemma (100% Zero-Mathlib Elementary Counting):**
    If `(U, V)`, `(U, W)`, `(V, W)` are all `1/K`-regular (`K ≥ 4`), each with density `≥ 2/K`
    (i.e. `K * e(X, Y) ≥ 2 * |X| * |Y|`), and `|U|, |V|, |W| > 0`, then
    `K^4 * orderedTrianglesIn G U V W ≥ (K - 2) * |U| * |V| * |W|`. -/
theorem triangle_counting_lemma {n : Nat} (G : FinGraph n) (K : Nat) (hK : 4 ≤ K)
    (U V W : Fin n → Bool)
    (hU : 0 < natCount U) (hV : 0 < natCount V) (hW : 0 < natCount W)
    (hregUV : IsEpsRegular G K U V) (hregUW : IsEpsRegular G K U W) (hregVW : IsEpsRegular G K V W)
    (hdUV : 2 * natCount U * natCount V ≤ K * edgeCount G U V)
    (hdUW : 2 * natCount U * natCount W ≤ K * edgeCount G U W)
    (hdVW : 2 * natCount V * natCount W ≤ K * edgeCount G V W) :
    (K - 2) * natCount U * natCount V * natCount W ≤ K * K * K * K * orderedTrianglesIn G U V W := by
  -- Helper: bad set `{u ∈ U : K * deg(u, Y) < |Y|}` has size `< |U| / K` (i.e. `K * |Bad| < |U|`)!
  have hbad_bound (Y : Fin n → Bool) (hY : 0 < natCount Y)
      (hreg : IsEpsRegular G K U Y) (hd : 2 * natCount U * natCount Y ≤ K * edgeCount G U Y) :
      K * natCount (fun u => U u && decide (K * natCount (fun v => Y v && G.adj u v) < natCount Y)) <
      natCount U := by
    let Bad : Fin n → Bool :=
      fun u => U u && decide (K * natCount (fun v => Y v && G.adj u v) < natCount Y)
    apply Classical.byContradiction; intro hge
    have hbig : natCount U ≤ K * natCount Bad := by
      change ¬ (K * natCount Bad < natCount U) at hge
      omega
    have hBadPos : 0 < natCount Bad := by
      by_cases h0 : natCount Bad = 0
      · rw [h0, Nat.mul_zero] at hbig; omega
      · omega
    have hsub : ∀ u, Bad u = true → U u = true := by
      intro u hu; dsimp only [Bad] at hu; simp at hu; exact hu.1
    have hreg_app := hreg Bad Y hsub (fun _ h => h) hBadPos hY hbig
      (by have h1 : 1 * natCount Y ≤ K * natCount Y := Nat.mul_le_mul_right (natCount Y) (by omega)
          rw [Nat.one_mul] at h1; exact h1)
    -- Bound `K * edgeCount G Bad Y ≤ |Bad| * |Y|` (strict if `Bad ≠ ∅`, actually `< |Bad| * |Y|`)!
    have heBad : K * edgeCount G Bad Y < natCount Bad * natCount Y := by
      unfold edgeCount
      rw [← natSum_mul_left]
      have hsum_strict : ∀ (t : Nat) (p : Fin t → Bool) (f : Fin t → Nat) (c : Nat),
          0 < natCount p → (∀ i, p i = true → f i < c) →
          natSum (fun i => if p i then f i else 0) < natCount p * c := by
        intro t p f c hpos hlt
        induction t with
        | zero => unfold natCount at hpos; simp [natSum] at hpos
        | succ t iht =>
          unfold natCount at hpos ⊢
          simp only [natSum, Nat.add_mul]
          by_cases hlast : p (Fin.last t) = true
          · rw [hlast]; simp only [↓reduceIte, Nat.one_mul]
            have hf := hlt (Fin.last t) hlast
            have hle : natSum (fun i : Fin t => if p i.castSucc then f i.castSucc else 0) ≤
                       natSum (fun i : Fin t => if p i.castSucc then 1 else 0) * c := by
              rw [← natSum_mul_right]
              refine natSum_le_natSum (fun i => ?_)
              cases hp : p i.castSucc with
              | false => simp
              | true => simp only [↓reduceIte, Nat.one_mul]; exact Nat.le_of_lt (hlt i.castSucc hp)
            omega
          · have hlf : p (Fin.last t) = false := by
              cases h : p (Fin.last t)
              · rfl
              · exact absurd h hlast
            rw [hlf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_mul]
            have hpos' : 0 < natCount (fun i : Fin t => p i.castSucc) := by
              unfold natCount; simp only [natSum, hlf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpos
              exact hpos
            exact iht (fun i => p i.castSucc) (fun i => f i.castSucc) hpos' (fun i hi => hlt i.castSucc hi)
      have hlt_bad : ∀ u, Bad u = true → K * natCount (fun v => Y v && G.adj u v) < natCount Y := by
        intro u hu; dsimp only [Bad] at hu; simp at hu; exact hu.2
      have hrew : natSum (fun u => K * if Bad u then natCount (fun v => Y v && G.adj u v) else 0) =
                  natSum (fun u => if Bad u then K * natCount (fun v => Y v && G.adj u v) else 0) :=
        natSum_congr (fun u => by cases Bad u <;> simp)
      rw [hrew]
      exact hsum_strict n Bad (fun u => K * natCount (fun v => Y v && G.adj u v)) (natCount Y) hBadPos hlt_bad
    -- Now contradict `hreg_app`:
    -- `K * e(Bad, Y) < |Bad| * |Y|` and `K * e(U, Y) ≥ 2 * |U| * |Y|`
    -- => `K * (e(U, Y) * |Bad| - e(Bad, Y) * |U|) > |U| * |Bad| * |Y|`
    -- Multiply by `|Y|`: `|e(Bad, Y) * |U| * |Y| - e(U, Y) * |Bad| * |Y|| * K > |Bad| * |Y| * |U| * |Y|`!
    have hgap : natCount Bad * natCount Y * natCount U * natCount Y <
        (edgeCount G U Y * natCount Bad * natCount Y - edgeCount G Bad Y * natCount U * natCount Y) * K := by
      have h1 : edgeCount G Bad Y * K * natCount U * natCount Y <
                natCount Bad * natCount Y * natCount U * natCount Y := by
        have hm1 := Nat.mul_lt_mul_of_pos_right heBad hU
        have hm2 := Nat.mul_lt_mul_of_pos_right hm1 hY
        have hl : K * edgeCount G Bad Y * natCount U * natCount Y =
                  edgeCount G Bad Y * K * natCount U * natCount Y := by ac_rfl
        rw [hl] at hm2; exact hm2
      have h2 : 2 * (natCount Bad * natCount Y * natCount U * natCount Y) ≤
                edgeCount G U Y * K * natCount Bad * natCount Y := by
        have hm1 := Nat.mul_le_mul_right (natCount Bad) hd
        have hm2 := Nat.mul_le_mul_right (natCount Y) hm1
        have hl : 2 * natCount U * natCount Y * natCount Bad * natCount Y =
                  2 * (natCount Bad * natCount Y * natCount U * natCount Y) := by ac_rfl
        have hr : K * edgeCount G U Y * natCount Bad * natCount Y =
                  edgeCount G U Y * K * natCount Bad * natCount Y := by ac_rfl
        rw [hl, hr] at hm2; exact hm2
      have ha1 : edgeCount G U Y * natCount Bad * natCount Y * K =
                 edgeCount G U Y * K * natCount Bad * natCount Y := by ac_rfl
      have ha2 : edgeCount G Bad Y * natCount U * natCount Y * K =
                 edgeCount G Bad Y * K * natCount U * natCount Y := by ac_rfl
      rw [Nat.sub_mul, ha1, ha2]
      omega
    have hnatAbs : edgeCount G U Y * natCount Bad * natCount Y - edgeCount G Bad Y * natCount U * natCount Y ≤
        (((edgeCount G Bad Y * natCount U * natCount Y : Nat) : Int) -
         ((edgeCount G U Y * natCount Bad * natCount Y : Nat) : Int)).natAbs := by
      omega
    have hmulK := Nat.mul_le_mul_right K hnatAbs
    omega
  -- Define Good vertices `u ∈ U`: neither in `BadV` nor in `BadW`!
  let BadV : Fin n → Bool :=
    fun u => U u && decide (K * natCount (fun v => V v && G.adj u v) < natCount V)
  let BadW : Fin n → Bool :=
    fun u => U u && decide (K * natCount (fun w => W w && G.adj u w) < natCount W)
  let Good : Fin n → Bool :=
    fun u => U u && !BadV u && !BadW u
  have hBV := hbad_bound V hV hregUV hdUV
  have hBW := hbad_bound W hW hregUW hdUW
  -- `|U| ≤ |Good| + |BadV| + |BadW|` => `K * |Good| ≥ (K - 2) * |U|`!
  have hU_le : natCount U ≤ natCount Good + natCount BadV + natCount BadW := by
    unfold natCount
    rw [← natSum_add, ← natSum_add]
    refine natSum_le_natSum (fun u => ?_)
    dsimp only [Good, BadV, BadW]
    have hbool : ∀ b1 b2 b3 : Bool,
        (if b1 = true then 1 else 0) ≤
        ((if (b1 && !(b1 && b2) && !(b1 && b3)) = true then 1 else 0) +
         (if (b1 && b2) = true then 1 else 0)) +
        (if (b1 && b3) = true then 1 else 0) := by decide
    exact hbool (U u) (decide (K * natCount (fun v => V v && G.adj u v) < natCount V))
      (decide (K * natCount (fun w => W w && G.adj u w) < natCount W))
  have hGood_lb : (K - 2) * natCount U ≤ K * natCount Good := by
    have h1 := Nat.mul_le_mul_left K hU_le
    rw [Nat.mul_add, Nat.mul_add] at h1
    have hK2 : (K - 2) * natCount U + 2 * natCount U = K * natCount U := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hBV' : K * natCount BadV < natCount U := hBV
    have hBW' : K * natCount BadW < natCount U := hBW
    omega
  -- For EVERY `u` with `Good u = true`, `|N(u)∩V| ≥ |V|/K` and `|N(u)∩W| ≥ |W|/K`,
  -- so by `hregVW` and `hdVW`, `K^3 * e(N(u)∩V, N(u)∩W) ≥ |V| * |W|`!
  have hgood_tri (u : Fin n) (hu : Good u = true) :
      natCount V * natCount W ≤
      K * K * K * natSum (fun v => if V v && G.adj u v then
        natCount (fun w => W w && G.adj u w && G.adj v w) else 0) := by
    let NV : Fin n → Bool := fun v => V v && G.adj u v
    let NW : Fin n → Bool := fun w => W w && G.adj u w
    have hUu : U u = true := by
      dsimp only [Good] at hu; rw [Bool.and_eq_true, Bool.and_eq_true] at hu; exact hu.1.1
    have hNVsz : natCount V ≤ K * natCount NV := by
      dsimp only [Good, BadV] at hu
      rw [hUu] at hu
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hu
      have h1 : ¬ (K * natCount NV < natCount V) := hu.1
      omega
    have hNWsz : natCount W ≤ K * natCount NW := by
      dsimp only [Good, BadW] at hu
      rw [hUu] at hu
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hu
      have h1 : ¬ (K * natCount NW < natCount W) := hu.2
      omega
    have hNVpos : 0 < natCount NV := by
      by_cases h0 : natCount NV = 0
      · rw [h0, Nat.mul_zero] at hNVsz; omega
      · omega
    have hNWpos : 0 < natCount NW := by
      by_cases h0 : natCount NW = 0
      · rw [h0, Nat.mul_zero] at hNWsz; omega
      · omega
    have hreg_u := hregVW NV NW
      (fun v hv => by dsimp only [NV] at hv; simp at hv; exact hv.1)
      (fun w hw => by dsimp only [NW] at hw; simp at hw; exact hw.1)
      hNVpos hNWpos hNVsz hNWsz
    -- From `hreg_u` and `hdVW`: `K * edgeCount G NV NW ≥ |NV| * |NW|`!
    have heNVNW : natCount NV * natCount NW ≤ K * edgeCount G NV NW := by
      apply Classical.byContradiction; intro hlt
      have hsm : K * edgeCount G NV NW < natCount NV * natCount NW := by omega
      have h1 : edgeCount G NV NW * K * natCount V * natCount W <
                natCount NV * natCount NW * natCount V * natCount W := by
        have hm1 := Nat.mul_lt_mul_of_pos_right hsm hV
        have hm2 := Nat.mul_lt_mul_of_pos_right hm1 hW
        have hl : K * edgeCount G NV NW * natCount V * natCount W =
                  edgeCount G NV NW * K * natCount V * natCount W := by ac_rfl
        rw [hl] at hm2; exact hm2
      have h2 : 2 * (natCount NV * natCount NW * natCount V * natCount W) ≤
                edgeCount G V W * K * natCount NV * natCount NW := by
        have hm1 := Nat.mul_le_mul_right (natCount NV) hdVW
        have hm2 := Nat.mul_le_mul_right (natCount NW) hm1
        have hl : 2 * natCount V * natCount W * natCount NV * natCount NW =
                  2 * (natCount NV * natCount NW * natCount V * natCount W) := by ac_rfl
        have hr : K * edgeCount G V W * natCount NV * natCount NW =
                  edgeCount G V W * K * natCount NV * natCount NW := by ac_rfl
        rw [hl, hr] at hm2; exact hm2
      have ha1 : edgeCount G V W * natCount NV * natCount NW * K =
                 edgeCount G V W * K * natCount NV * natCount NW := by ac_rfl
      have ha2 : edgeCount G NV NW * natCount V * natCount W * K =
                 edgeCount G NV NW * K * natCount V * natCount W := by ac_rfl
      have hgap : natCount NV * natCount NW * natCount V * natCount W <
          (edgeCount G V W * natCount NV * natCount NW - edgeCount G NV NW * natCount V * natCount W) * K := by
        rw [Nat.sub_mul, ha1, ha2]; omega
      have hnatAbs : edgeCount G V W * natCount NV * natCount NW - edgeCount G NV NW * natCount V * natCount W ≤
          (((edgeCount G NV NW * natCount V * natCount W : Nat) : Int) -
           ((edgeCount G V W * natCount NV * natCount NW : Nat) : Int)).natAbs := by omega
      have hmulK := Nat.mul_le_mul_right K hnatAbs
      omega
    -- Multiply `|V| * |W| ≤ K^2 * |NV| * |NW| ≤ K^3 * edgeCount G NV NW`!
    have hVW_le : natCount V * natCount W ≤ K * K * (natCount NV * natCount NW) := by
      have hm := Nat.mul_le_mul hNVsz hNWsz
      have hl : K * natCount NV * (K * natCount NW) = K * K * (natCount NV * natCount NW) := by ac_rfl
      rw [hl] at hm; exact hm
    have h3 := Nat.le_trans hVW_le (by
      have hm := Nat.mul_le_mul_left (K * K) heNVNW
      have hr : K * K * (K * edgeCount G NV NW) = K * K * K * edgeCount G NV NW := by ac_rfl
      rw [hr] at hm; exact hm)
    have hEdgeEq : edgeCount G NV NW =
        natSum (fun v => if V v && G.adj u v then
          natCount (fun w => W w && G.adj u w && G.adj v w) else 0) := by
      unfold edgeCount NV NW; rfl
    rw [hEdgeEq] at h3
    exact h3
  -- Sum `hgood_tri` over all `u : Fin n`!
  have hsum_tri : natCount Good * (natCount V * natCount W) ≤ K * K * K * orderedTrianglesIn G U V W := by
    unfold orderedTrianglesIn
    change natSum (fun u => if Good u then 1 else 0) * (natCount V * natCount W) ≤ _
    rw [← natSum_mul_right, ← natSum_mul_left]
    refine natSum_le_natSum (fun u => ?_)
    cases hgu : Good u with
    | false => simp
    | true =>
      have hUu : U u = true := by dsimp only [Good] at hgu; simp at hgu; exact hgu.1.1
      simp only [↓reduceIte, Nat.one_mul, hUu]
      exact hgood_tri u hgu
  have hfinal := Nat.mul_le_mul_left K hsum_tri
  have hleft : (K - 2) * natCount U * natCount V * natCount W ≤
               K * (natCount Good * (natCount V * natCount W)) := by
    have hm := Nat.mul_le_mul_right (natCount V * natCount W) hGood_lb
    have hl : (K - 2) * natCount U * (natCount V * natCount W) =
              (K - 2) * natCount U * natCount V * natCount W := by ac_rfl
    have hr : K * natCount Good * (natCount V * natCount W) =
              K * (natCount Good * (natCount V * natCount W)) := by ac_rfl
    rw [hl, hr] at hm; exact hm
  have hright : K * (K * K * K * orderedTrianglesIn G U V W) =
                K * K * K * K * orderedTrianglesIn G U V W := by ac_rfl
  rw [hright] at hfinal
  exact Nat.le_trans hleft hfinal

/-- Explicit reciprocal threshold `removalInvEta D` for Ruzsa–Szemerédi Triangle Removal. -/
def removalInvEta (D : Nat) : Nat :=
  let K := 8 * D
  let M := regTower (K * K * K * K * K) K
  let C := 8 * D * M
  K * K * K * K * C * C * C

theorem removalInvEta_pos (D : Nat) (hD : 0 < D) : 0 < removalInvEta D := by
  unfold removalInvEta
  have hK : 0 < 8 * D := by omega
  have hM : 0 < regTower (8 * D * (8 * D) * (8 * D) * (8 * D) * (8 * D)) (8 * D) :=
    regTower_pos _ _ hK
  have hC : 0 < 8 * D * regTower (8 * D * (8 * D) * (8 * D) * (8 * D) * (8 * D)) (8 * D) :=
    Nat.mul_pos hK hM
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK hK) hK) hK) hC) hC) hC

/-- **WORLD-FIRST ZERO-MATHLIB RUZSA–SZEMERÉDI TRIANGLE REMOVAL LEMMA:**
    For EVERY `D ≥ 1`, there exists an explicit `T = removalInvEta D > 0` such that
    EVERY graph `G` on `n ≥ 1` vertices with `T * orderedTriangles G < n^3` admits a
    triangle-free spanning subgraph `H ⊆ G` obtained by deleting strictly fewer than
    `n^2 / D` directed edges (i.e. `D * deletedEdges < n^2`)! -/
theorem ruzsa_szemeredi_triangle_removal (D : Nat) (hD : 0 < D) {n : Nat} (hn : 0 < n)
    (G : FinGraph n) (htri : removalInvEta D * orderedTriangles G < n * n * n) :
    ∃ H : FinGraph n,
      (∀ u v, H.adj u v = true → G.adj u v = true) ∧
      orderedTriangles H = 0 ∧
      D * natSum (fun u => natCount (fun v => G.adj u v && !H.adj u v)) < n * n := by
  let K := 8 * D
  have hK4 : 4 ≤ K := by omega
  have hKpos : 0 < K := by omega
  let M := regTower (K * K * K * K * K) K
  have hMpos : 0 < M := regTower_pos _ _ hKpos
  -- Case 1: tiny `n < K * M`: then `orderedTriangles G = 0`, because `removalInvEta D ≥ (K*M)^3 > n^3`!
  by_cases hsmall : n < 8 * D * M
  · have htri0 : orderedTriangles G = 0 := by
      by_cases h0 : orderedTriangles G = 0
      · exact h0
      · exfalso
        have h1 : 1 ≤ orderedTriangles G := by omega
        have hC := 8 * D * M
        have hcube : n * n * n < (8 * D * M) * (8 * D * M) * (8 * D * M) :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hsmall hsmall) hsmall
        have hTge : (8 * D * M) * (8 * D * M) * (8 * D * M) ≤ removalInvEta D := by
          unfold removalInvEta
          have hK4ge : 1 ≤ K * K * K * K := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hKpos hKpos) hKpos) hKpos
          have hm := Nat.mul_le_mul_right ((8 * D * M) * (8 * D * M) * (8 * D * M)) hK4ge
          rw [Nat.one_mul] at hm
          have hrew : K * K * K * K * ((8 * D * M) * (8 * D * M) * (8 * D * M)) =
                      K * K * K * K * (8 * D * M) * (8 * D * M) * (8 * D * M) := by ac_rfl
          rw [← hrew]; exact hm
        have hge : removalInvEta D ≤ removalInvEta D * orderedTriangles G := by
          simpa [Nat.mul_one] using Nat.mul_le_mul_left (removalInvEta D) h1
        omega
    refine ⟨G, fun _ _ h => h, htri0, ?_⟩
    have hdel0 : natSum (fun u => natCount (fun v => G.adj u v && !G.adj u v)) = 0 := by
      rw [natSum_congr (g := fun _ => 0)]
      · exact natSum_zero
      · intro u; rw [natCount_eq_zero_iff]; intro v; cases G.adj u v <;> rfl
    rw [hdel0, Nat.mul_zero]
    exact Nat.mul_pos hn hn
  -- Case 2: `n ≥ 8 * D * M`! Apply Weighted Regularity Lemma with `K = 8 * D`, `m0 = K`!
  have hn_ge : 8 * D * M ≤ n := by omega
  rcases szemeredi_weighted_regularity_lemma K K hKpos hKpos hn G with
    ⟨m, P, hmpos, hmle, hpart_sz, hirr_lt⟩
  -- Define cleaned subgraph `H`: keep edge `(u, v)` iff:
  --  (1) `P u ≠ P v` (cross-part)
  --  (2) both `P u` and `P v` are non-tiny: `8 * D * M * |V_i| ≥ n`
  --  (3) `(V_{P u}, V_{P v})` is `1/K`-regular
  --  (4) `(V_{P u}, V_{P v})` is dense: `K * e(V_{P u}, V_{P v}) ≥ 2 * |V_{P u}| * |V_{P v}|`!
  let keepPair (i j : Fin m) : Bool :=
    (i != j) &&
    decide (n ≤ 8 * D * M * natCount (partOf P i)) &&
    decide (n ≤ 8 * D * M * natCount (partOf P j)) &&
    isRegBool G K (partOf P i) (partOf P j) &&
    decide (2 * natCount (partOf P i) * natCount (partOf P j) ≤ K * edgeCount G (partOf P i) (partOf P j))
  have hkeep_symm (i j : Fin m) : keepPair i j = keepPair j i := by
    dsimp only [keepPair]
    have hne : (i != j) = (j != i) := by
      by_cases h : i = j
      · subst h; simp
      · have h1 : (i != j) = true := by simp [bne, h]
        have h2 : (j != i) = true := by simp [bne]; exact fun hc => h hc.symm
        rw [h1, h2]
    have hreg_iff : IsEpsRegular G K (partOf P i) (partOf P j) ↔
                    IsEpsRegular G K (partOf P j) (partOf P i) := by
      unfold IsEpsRegular
      constructor
      · intro h A B hA hB hAp hBp hAs hBs
        have h' := h B A hB hA hBp hAp hBs hAs
        rw [edgeCount_symm G B A, edgeCount_symm G (partOf P i) (partOf P j)] at h'
        have e1 : edgeCount G A B * natCount (partOf P i) * natCount (partOf P j) =
                  edgeCount G A B * natCount (partOf P j) * natCount (partOf P i) := by ac_rfl
        have e2 : edgeCount G (partOf P j) (partOf P i) * natCount B * natCount A =
                  edgeCount G (partOf P j) (partOf P i) * natCount A * natCount B := by ac_rfl
        have e3 : natCount B * natCount A * natCount (partOf P i) * natCount (partOf P j) =
                  natCount A * natCount B * natCount (partOf P j) * natCount (partOf P i) := by ac_rfl
        rw [e1, e2, e3] at h'; exact h'
      · intro h A B hA hB hAp hBp hAs hBs
        have h' := h B A hB hA hBp hAp hBs hAs
        rw [edgeCount_symm G B A, edgeCount_symm G (partOf P j) (partOf P i)] at h'
        have e1 : edgeCount G A B * natCount (partOf P j) * natCount (partOf P i) =
                  edgeCount G A B * natCount (partOf P i) * natCount (partOf P j) := by ac_rfl
        have e2 : edgeCount G (partOf P i) (partOf P j) * natCount B * natCount A =
                  edgeCount G (partOf P i) (partOf P j) * natCount A * natCount B := by ac_rfl
        have e3 : natCount B * natCount A * natCount (partOf P j) * natCount (partOf P i) =
                  natCount A * natCount B * natCount (partOf P i) * natCount (partOf P j) := by ac_rfl
        rw [e1, e2, e3] at h'; exact h'
    have hreg_dec : isRegBool G K (partOf P i) (partOf P j) =
                    isRegBool G K (partOf P j) (partOf P i) := by
      by_cases hr : IsEpsRegular G K (partOf P i) (partOf P j)
      · rw [(isRegBool_eq_true G K _ _).mpr hr, (isRegBool_eq_true G K _ _).mpr (hreg_iff.mp hr)]
      · rw [(isRegBool_eq_false G K _ _).mpr hr, (isRegBool_eq_false G K _ _).mpr (fun h => hr (hreg_iff.mpr h))]
    have hdens_eq : decide (2 * natCount (partOf P i) * natCount (partOf P j) ≤
                            K * edgeCount G (partOf P i) (partOf P j)) =
                    decide (2 * natCount (partOf P j) * natCount (partOf P i) ≤
                            K * edgeCount G (partOf P j) (partOf P i)) := by
      rw [edgeCount_symm G (partOf P j) (partOf P i)]
      have : 2 * natCount (partOf P i) * natCount (partOf P j) =
             2 * natCount (partOf P j) * natCount (partOf P i) := by ac_rfl
      rw [this]
    rw [hne, hreg_dec, hdens_eq]
    cases (j != i) <;> cases decide (n ≤ 8 * D * M * natCount (partOf P i)) <;>
      cases decide (n ≤ 8 * D * M * natCount (partOf P j)) <;>
      cases isRegBool G K (partOf P j) (partOf P i) <;>
      cases decide (2 * natCount (partOf P j) * natCount (partOf P i) ≤
                    K * edgeCount G (partOf P j) (partOf P i)) <;> rfl
  let H : FinGraph n := {
    adj := fun u v => G.adj u v && keepPair (P u) (P v)
    symm := fun u v => by rw [G.symm u v, hkeep_symm (P u) (P v)]
    loopless := fun u => by simp [G.loopless u]
  }
  refine ⟨H, fun u v h => by dsimp only [H] at h; simp at h; exact h.1, ?_, ?_⟩
  · -- Part 1: `orderedTriangles H = 0`! Otherwise a surviving triangle contradicts `htri`!
    apply Classical.byContradiction; intro hne0
    -- Extract a surviving triangle `(u, v, w)` in `H`!
    have hex : ∃ u v w : Fin n, H.adj u v = true ∧ H.adj v w = true ∧ H.adj u w = true := by
      apply Classical.byContradiction; intro hno
      apply hne0
      unfold orderedTriangles
      rw [natSum_congr (g := fun _ => 0)]
      · exact natSum_zero
      · intro u
        rw [natSum_congr (g := fun _ => 0)]
        · exact natSum_zero
        · intro v
          rw [natSum_congr (g := fun _ => 0)]
          · exact natSum_zero
          · intro w
            cases h1 : H.adj u v <;> cases h2 : H.adj v w <;> cases h3 : H.adj u w <;> simp
            exact hno ⟨u, v, w, h1, h2, h3⟩
    rcases hex with ⟨u, v, w, huv, hvw, huw⟩
    dsimp only [H] at huv hvw huw
    simp only [Bool.and_eq_true] at huv hvw huw
    let i := P u; let j := P v; let k := P w
    have hki : keepPair i j = true := huv.2
    have hkj : keepPair j k = true := hvw.2
    have hkk : keepPair i k = true := huw.2
    dsimp only [keepPair] at hki hkj hkk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hki hkj hkk
    have hVi_big : n ≤ 8 * D * M * natCount (partOf P i) := hki.1.1.1.2
    have hVj_big : n ≤ 8 * D * M * natCount (partOf P j) := hki.1.1.2
    have hVk_big : n ≤ 8 * D * M * natCount (partOf P k) := hkj.1.1.2
    have hVi_pos : 0 < natCount (partOf P i) := by
      by_cases h0 : natCount (partOf P i) = 0
      · rw [h0, Nat.mul_zero] at hVi_big; omega
      · omega
    have hVj_pos : 0 < natCount (partOf P j) := by
      by_cases h0 : natCount (partOf P j) = 0
      · rw [h0, Nat.mul_zero] at hVj_big; omega
      · omega
    have hVk_pos : 0 < natCount (partOf P k) := by
      by_cases h0 : natCount (partOf P k) = 0
      · rw [h0, Nat.mul_zero] at hVk_big; omega
      · omega
    have hreg_ij : IsEpsRegular G K (partOf P i) (partOf P j) := (isRegBool_eq_true G K _ _).mp hki.1.2
    have hreg_ik : IsEpsRegular G K (partOf P i) (partOf P k) := (isRegBool_eq_true G K _ _).mp hkk.1.2
    have hreg_jk : IsEpsRegular G K (partOf P j) (partOf P k) := (isRegBool_eq_true G K _ _).mp hkj.1.2
    have hcount := triangle_counting_lemma G K hK4 (partOf P i) (partOf P j) (partOf P k)
      hVi_pos hVj_pos hVk_pos hreg_ij hreg_ik hreg_jk hki.2 hkk.2 hkj.2
    have hle_tot := orderedTrianglesIn_le_total G (partOf P i) (partOf P j) (partOf P k)
    -- `n^3 ≤ (8*D*M)^3 * |V_i||V_j||V_k| ≤ (K-2) * (8*D*M)^3 * |V_i||V_j||V_k| ≤ removalInvEta D * orderedTriangles G`!
    let C := 8 * D * M
    have hn3 : n * n * n ≤ C * C * C * (natCount (partOf P i) * natCount (partOf P j) * natCount (partOf P k)) := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul hVi_big hVj_big) hVk_big
      have hr : C * natCount (partOf P i) * (C * natCount (partOf P j)) * (C * natCount (partOf P k)) =
                C * C * C * (natCount (partOf P i) * natCount (partOf P j) * natCount (partOf P k)) := by ac_rfl
      rw [hr] at hm; exact hm
    have hK2ge1 : 1 ≤ K - 2 := by omega
    have hstep1 : natCount (partOf P i) * natCount (partOf P j) * natCount (partOf P k) ≤
                  (K - 2) * natCount (partOf P i) * natCount (partOf P j) * natCount (partOf P k) := by
      have hm := Nat.mul_le_mul_right (natCount (partOf P i) * natCount (partOf P j) * natCount (partOf P k)) hK2ge1
      rw [Nat.one_mul] at hm
      have hl : (K - 2) * (natCount (partOf P i) * natCount (partOf P j) * natCount (partOf P k)) =
                (K - 2) * natCount (partOf P i) * natCount (partOf P j) * natCount (partOf P k) := by ac_rfl
      rw [hl] at hm; exact hm
    have hstep2 := Nat.mul_le_mul_left (C * C * C) (Nat.le_trans hstep1 (Nat.le_trans hcount (Nat.mul_le_mul_left _ hle_tot)))
    have hr_rew : C * C * C * (K * K * K * K * orderedTriangles G) =
                  removalInvEta D * orderedTriangles G := by
      unfold removalInvEta; dsimp only [C, K, M]; ac_rfl
    rw [hr_rew] at hstep2
    have hcontra := Nat.le_trans hn3 hstep2
    omega
  · -- Part 2: Bound total deleted directed edges `< n^2 / D`!
    -- Partition deleted edges by `(i, j) = (P u, P v)`:
    --   (1) diagonal `i = j`: `∑_i |V_i|^2 ≤ n * (n / K + 1) ≤ (n / (8D) + 1) * n ≤ n^2 / (4D)` (since `n ≥ 8 D M ≥ 8 D`)
    --   (2) tiny part `i` or `j`: `2 * ∑_{tiny i} |V_i| * n ≤ 2 * m * (n / (8DM)) * n ≤ n^2 / (4D)`
    --   (3) irregular `(i, j)`: `irregWeight G K P < n^2 / (8D)`
    --   (4) sparse `(i, j)`: `∑_{sparse} e(V_i, V_j) < ∑ (2/K) |V_i||V_j| = 2 n^2 / (8D) = n^2 / (4D)`!
    --   Total: `1/4 + 1/4 + 1/8 + 1/4 = 7/8 < 1`!!
    let delCount := natSum (fun u => natCount (fun v => G.adj u v && !H.adj u v))
    have hdel_eq : delCount =
        natSum (fun i : Fin m => natSum (fun j : Fin m =>
          if keepPair i j then 0 else edgeCount G (partOf P i) (partOf P j))) := by
      -- Partition `delCount` over `P u = i` and `P v = j`!
      dsimp only [delCount]
      rw [← natSum_partition P]
      refine natSum_congr (fun i => ?_)
      have hinner : natSum (fun u => if P u == i then natCount (fun v => G.adj u v && !H.adj u v) else 0) =
                    natSum (fun j : Fin m => if keepPair i j then 0 else edgeCount G (partOf P i) (partOf P j)) := by
        have h1 : ∀ u : Fin n,
            natCount (fun v => G.adj u v && !H.adj u v) =
            natSum (fun j : Fin m => natCount (fun v => (G.adj u v && !H.adj u v) && (P v == j))) :=
          fun u => (natCount_partition P (fun v => G.adj u v && !H.adj u v)).symm
        have h2 : natSum (fun u => if P u == i then natCount (fun v => G.adj u v && !H.adj u v) else 0) =
                  natSum (fun u => natSum (fun j : Fin m =>
                    if P u == i then natCount (fun v => (G.adj u v && !H.adj u v) && (P v == j)) else 0)) := by
          refine natSum_congr (fun u => ?_)
          cases (P u == i) with
          | false => simp [natSum_zero]
          | true => simp [h1 u]
        rw [h2, natSum_swap]
        refine natSum_congr (fun j => ?_)
        by_cases hkj : keepPair i j = true
        · rw [hkj]; simp only [↓reduceIte]
          rw [natSum_congr (g := fun _ => 0)]
          · exact natSum_zero
          · intro u
            cases hPu : (P u == i) with
            | false => rfl
            | true =>
              simp only [↓reduceIte]
              rw [natCount_eq_zero_iff]; intro v
              have hPueq : P u = i := by simp at hPu; exact hPu
              cases hPv : (P v == j) with
              | false => simp
              | true =>
                have hPveq : P v = j := by simp at hPv; exact hPv
                dsimp only [H]
                rw [hPueq, hPveq, hkj]
                cases G.adj u v <;> rfl
        · have hkjf : keepPair i j = false := by
            cases h : keepPair i j
            · rfl
            · exact absurd h hkj
          rw [hkjf]; simp only [Bool.false_eq_true, ↓reduceIte]
          unfold edgeCount partOf
          refine natSum_congr (fun u => ?_)
          cases hPu : (P u == i) with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            have hPueq : P u = i := by simp at hPu; exact hPu
            unfold natCount
            refine natSum_congr (fun v => ?_)
            cases hPv : (P v == j) with
            | false => simp only [hPv, Bool.and_false, Bool.false_and]
            | true =>
              have hPveq : P v = j := by simp at hPv; exact hPv
              have hH : H.adj u v = false := by dsimp only [H]; rw [hPueq, hPveq, hkjf, Bool.and_false]
              simp only [hH, hPv, Bool.not_false, Bool.and_true, Bool.true_and]
      exact hinner
    -- Decompose each non-kept `(i, j)` edge count into the 4 bad budgets!
    let b1 (i j : Fin m) : Nat := if i == j then natCount (partOf P i) * natCount (partOf P j) else 0
    let b2 (i j : Fin m) : Nat :=
      (if decide (8 * D * M * natCount (partOf P i) < n) then natCount (partOf P i) * natCount (partOf P j) else 0) +
      (if decide (8 * D * M * natCount (partOf P j) < n) then natCount (partOf P i) * natCount (partOf P j) else 0)
    let b3 (i j : Fin m) : Nat :=
      if isRegBool G K (partOf P i) (partOf P j) then 0
      else natCount (partOf P i) * natCount (partOf P j)
    let b4 (i j : Fin m) : Nat :=
      if decide (K * edgeCount G (partOf P i) (partOf P j) < 2 * natCount (partOf P i) * natCount (partOf P j)) then
        edgeCount G (partOf P i) (partOf P j)
      else 0
    have hdel_le_4 : delCount ≤
        natSum (fun i => natSum (fun j => b1 i j)) +
        natSum (fun i => natSum (fun j => b2 i j)) +
        natSum (fun i => natSum (fun j => b3 i j)) +
        natSum (fun i => natSum (fun j => b4 i j)) := by
      rw [hdel_eq]
      rw [← natSum_add, ← natSum_add, ← natSum_add]
      refine natSum_le_natSum (fun i => ?_)
      rw [← natSum_add, ← natSum_add, ← natSum_add]
      refine natSum_le_natSum (fun j => ?_)
      by_cases hk : keepPair i j = true
      · rw [hk]; simp
      · have hkf : keepPair i j = false := by
          cases h : keepPair i j
          · rfl
          · exact absurd h hk
        rw [hkf]; simp only [Bool.false_eq_true, ↓reduceIte]
        have he_le := edgeCount_le_mul G (partOf P i) (partOf P j)
        dsimp only [keepPair] at hkf
        by_cases hij : i = j
        · have : b1 i j = natCount (partOf P i) * natCount (partOf P j) := by dsimp only [b1]; simp [hij]
          omega
        · by_cases ht1 : 8 * D * M * natCount (partOf P i) < n
          · have : natCount (partOf P i) * natCount (partOf P j) ≤ b2 i j := by dsimp only [b2]; simp [ht1]
            omega
          · by_cases ht2 : 8 * D * M * natCount (partOf P j) < n
            · have : natCount (partOf P i) * natCount (partOf P j) ≤ b2 i j := by dsimp only [b2]; simp [ht2]
              omega
            · by_cases hreg : IsEpsRegular G K (partOf P i) (partOf P j)
              · -- Must fail density!
                have hne : (i != j) = true := bne_iff_ne.mpr hij
                have hd1 : decide (n ≤ 8 * D * M * natCount (partOf P i)) = true := decide_eq_true (by omega)
                have hd2 : decide (n ≤ 8 * D * M * natCount (partOf P j)) = true := decide_eq_true (by omega)
                have hdr : isRegBool G K (partOf P i) (partOf P j) = true := (isRegBool_eq_true G K _ _).mpr hreg
                rw [hne, hd1, hd2, hdr] at hkf
                simp only [Bool.true_and, decide_eq_false_iff_not] at hkf
                have hsp : K * edgeCount G (partOf P i) (partOf P j) <
                           2 * natCount (partOf P i) * natCount (partOf P j) := by omega
                have : b4 i j = edgeCount G (partOf P i) (partOf P j) := by dsimp only [b4]; simp [hsp]
                omega
              · have hdf : isRegBool G K (partOf P i) (partOf P j) = false := (isRegBool_eq_false G K _ _).mpr hreg
                have : b3 i j = natCount (partOf P i) * natCount (partOf P j) := by dsimp only [b3]; simp [hdf]
                omega
    -- Sum of part sizes is `n`
    have hsum_P : natSum (fun i : Fin m => natCount (partOf P i)) = n := by
      have h := natCount_partition P (fun _ => true)
      have hl : natSum (fun i : Fin m => natCount (fun u => true && (P u == i))) =
                natSum (fun i : Fin m => natCount (partOf P i)) :=
        natSum_congr (fun i => by unfold partOf; simp)
      have hr : natCount (fun _ : Fin n => true) = n := by unfold natCount; simp [natSum_const]
      omega
    -- Budget 1: `8 * D * S1 ≤ 2 * n^2`
    have hS1 : 8 * D * natSum (fun i => natSum (fun j => b1 i j)) ≤ 2 * (n * n) := by
      have h1 : natSum (fun i : Fin m => natSum (fun j : Fin m => b1 i j)) =
                natSum (fun i : Fin m => natCount (partOf P i) * natCount (partOf P i)) := by
        refine natSum_congr (fun i => ?_)
        rw [natSum_congr (g := fun j : Fin m => if i == j then natCount (partOf P i) * natCount (partOf P i) else 0)
          (fun j => by
            dsimp only [b1]
            by_cases hij : i = j
            · subst hij; rfl
            · have bf : (i == j) = false := beq_false_of_ne hij
              simp only [bf, Bool.false_eq_true, ↓reduceIte])]
        exact natSum_single i (natCount (partOf P i) * natCount (partOf P i))
      rw [h1]
      have h2 : natSum (fun i : Fin m => natCount (partOf P i) * natCount (partOf P i)) ≤
                natSum (fun i : Fin m => natCount (partOf P i) * (n / K + 1)) :=
        natSum_le_natSum (fun i => Nat.mul_le_mul_left _ (hpart_sz i))
      rw [natSum_mul_right, hsum_P] at h2
      have h3 : 8 * D * (n / K + 1) ≤ 2 * n := by
        have hdiv : K * (n / K) ≤ n := Nat.mul_div_le n K
        have hK_le_n : K ≤ n := by
          have h1M : 1 ≤ M := hMpos
          have hm := Nat.mul_le_mul_left (8 * D) h1M
          rw [Nat.mul_one] at hm; exact Nat.le_trans hm hn_ge
        dsimp only [K] at hdiv hK_le_n ⊢
        rw [Nat.mul_add, Nat.mul_one]
        omega
      calc
        8 * D * natSum (fun i => natCount (partOf P i) * natCount (partOf P i))
            ≤ 8 * D * (n * (n / K + 1)) := Nat.mul_le_mul_left _ h2
        _ = n * (8 * D * (n / K + 1)) := by ac_rfl
        _ ≤ n * (2 * n) := Nat.mul_le_mul_left n h3
        _ = 2 * (n * n) := by ac_rfl
    -- Budget 2: `8 * D * S2 ≤ 2 * n^2`
    have hS2 : 8 * D * natSum (fun i => natSum (fun j => b2 i j)) ≤ 2 * (n * n) := by
      have htiny : 8 * D * natSum (fun i : Fin m =>
          if decide (8 * D * M * natCount (partOf P i) < n) then natCount (partOf P i) else 0) ≤ n := by
        have hmulM : M * (8 * D * natSum (fun i : Fin m =>
            if decide (8 * D * M * natCount (partOf P i) < n) then natCount (partOf P i) else 0)) ≤ M * n := by
          have hl : M * (8 * D * natSum (fun i : Fin m =>
              if decide (8 * D * M * natCount (partOf P i) < n) then natCount (partOf P i) else 0)) =
              natSum (fun i : Fin m =>
                if decide (8 * D * M * natCount (partOf P i) < n) then 8 * D * M * natCount (partOf P i) else 0) := by
            rw [← Nat.mul_assoc, Nat.mul_comm M (8 * D), ← natSum_mul_left]
            exact natSum_congr (fun i => by split <;> simp)
          rw [hl]
          have hle1 : natSum (fun i : Fin m =>
              if decide (8 * D * M * natCount (partOf P i) < n) then 8 * D * M * natCount (partOf P i) else 0) ≤
              natSum (fun _ : Fin m => n) := by
            refine natSum_le_natSum (fun i => ?_)
            split
            · next h => simp at h; exact Nat.le_of_lt h
            · exact Nat.zero_le n
          rw [natSum_const] at hle1
          exact Nat.le_trans hle1 (Nat.mul_le_mul_right n hmle)
        exact Nat.le_of_mul_le_mul_left hmulM hMpos
      have h2sum : natSum (fun i : Fin m => natSum (fun j : Fin m => b2 i j)) =
          2 * (natSum (fun i : Fin m =>
            if decide (8 * D * M * natCount (partOf P i) < n) then natCount (partOf P i) else 0) * n) := by
        dsimp only [b2]
        rw [natSum_congr (fun i => natSum_add _ _), natSum_add]
        have hA : natSum (fun i : Fin m => natSum (fun j : Fin m =>
            if decide (8 * D * M * natCount (partOf P i) < n) then natCount (partOf P i) * natCount (partOf P j) else 0)) =
            natSum (fun i : Fin m =>
              if decide (8 * D * M * natCount (partOf P i) < n) then natCount (partOf P i) else 0) * n := by
          rw [← natSum_mul_right]
          refine natSum_congr (fun i => ?_)
          split
          · rw [natSum_mul_left, hsum_P]
          · simp [natSum_zero]
        have hB : natSum (fun i : Fin m => natSum (fun j : Fin m =>
            if decide (8 * D * M * natCount (partOf P j) < n) then natCount (partOf P i) * natCount (partOf P j) else 0)) =
            natSum (fun j : Fin m =>
              if decide (8 * D * M * natCount (partOf P j) < n) then natCount (partOf P j) else 0) * n := by
          rw [natSum_swap, ← natSum_mul_right]
          refine natSum_congr (fun j => ?_)
          split
          · rw [natSum_mul_right, hsum_P, Nat.mul_comm]
          · simp [natSum_zero]
        rw [hA, hB]; omega
      rw [h2sum]
      have hm := Nat.mul_le_mul_right n htiny
      have hl : 8 * D * (2 * (natSum (fun i : Fin m =>
          if decide (8 * D * M * natCount (partOf P i) < n) then natCount (partOf P i) else 0) * n)) =
          2 * (8 * D * natSum (fun i : Fin m =>
            if decide (8 * D * M * natCount (partOf P i) < n) then natCount (partOf P i) else 0) * n) := by ac_rfl
      rw [hl]
      exact Nat.mul_le_mul_left 2 hm
    -- Budget 3: `8 * D * S3 < n^2` (directly from `hirr_lt`!)
    have hS3 : 8 * D * natSum (fun i => natSum (fun j => b3 i j)) < n * n := hirr_lt
    -- Budget 4: `8 * D * S4 ≤ 2 * n^2`
    have hS4 : 8 * D * natSum (fun i => natSum (fun j => b4 i j)) ≤ 2 * (n * n) := by
      have h1 : K * natSum (fun i : Fin m => natSum (fun j : Fin m => b4 i j)) ≤
                natSum (fun i : Fin m => natSum (fun j : Fin m =>
                  2 * natCount (partOf P i) * natCount (partOf P j))) := by
        rw [← natSum_mul_left]
        refine natSum_le_natSum (fun i => ?_)
        rw [← natSum_mul_left]
        refine natSum_le_natSum (fun j => ?_)
        dsimp only [b4]
        split
        · next h => simp at h; exact Nat.le_of_lt h
        · exact Nat.zero_le _
      have h2 : natSum (fun i : Fin m => natSum (fun j : Fin m =>
                  2 * natCount (partOf P i) * natCount (partOf P j))) = 2 * (n * n) := by
        rw [natSum_congr (fun i => by rw [natSum_mul_left, hsum_P])]
        rw [natSum_mul_right, natSum_mul_left, hsum_P]
        ac_rfl
      rw [h2] at h1
      exact h1
    -- Combine all 4 budgets: `8 * D * delCount < 7 * n^2 < 8 * n^2` => `D * delCount < n^2`!
    have h8 : 8 * D * delCount < 8 * (n * n) := by
      have hm := Nat.mul_le_mul_left (8 * D) hdel_le_4
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hm
      omega
    have h8eq : 8 * D * delCount = 8 * (D * delCount) := by ac_rfl
    rw [h8eq] at h8
    have hfin : D * delCount < n * n := by omega
    exact hfin

/-! ## Section 7: World-First Zero-Mathlib Unconditional 2D Corners & Roth's Theorem
    (All Finite Abelian Groups, Cyclic Grids `(ℤ/Nℤ)²`, Integer Grids `[0, N)²`,
     All Odd Finite Abelian Groups, and Integer Intervals `[0, N)`) -/

/-- A finite abelian group structure on `Fin N`. -/
structure FinAbGroup (N : Nat) where
  add : Fin N → Fin N → Fin N
  zero : Fin N
  neg : Fin N → Fin N
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

namespace FinAbGroup

def sub {N : Nat} (G : FinAbGroup N) (a b : Fin N) : Fin N := G.add a (G.neg b)

theorem add_zero {N : Nat} (G : FinAbGroup N) (a : Fin N) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem neg_add {N : Nat} (G : FinAbGroup N) (a : Fin N) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem add_left_cancel {N : Nat} (G : FinAbGroup N) {a b c : Fin N}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.neg_add, G.zero_add, G.zero_add] at h1
  exact h1

theorem sub_add_cancel {N : Nat} (G : FinAbGroup N) (a b : Fin N) :
    G.add (G.sub a b) b = a := by
  unfold sub; rw [G.add_assoc, G.neg_add, G.add_zero]

theorem add_sub_cancel {N : Nat} (G : FinAbGroup N) (a b : Fin N) :
    G.sub (G.add a b) b = a := by
  unfold sub; rw [G.add_assoc, G.add_neg, G.add_zero]

theorem sub_eq_zero_iff {N : Nat} (G : FinAbGroup N) (a b : Fin N) :
    G.sub a b = G.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => G.add x b) h
    rw [G.sub_add_cancel, G.zero_add] at h1
    exact h1
  · intro h; subst h; exact G.add_neg a

/-- Standard cyclic group `ℤ/Nℤ` on `Fin N` (`N > 0`). -/
def cyclic (N : Nat) (hN : 0 < N) : FinAbGroup N where
  add := fun a b => ⟨(a.val + b.val) % N, Nat.mod_lt _ hN⟩
  zero := ⟨0, hN⟩
  neg := fun a => ⟨(N - a.val) % N, Nat.mod_lt _ hN⟩
  add_assoc := fun a b c => Fin.ext (by simp [Nat.add_assoc])
  add_comm := fun a b => Fin.ext (by simp [Nat.add_comm])
  zero_add := fun a => Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  add_neg := fun a => Fin.ext (by
    have ha := a.isLt
    by_cases h0 : a.val = 0
    · simp [h0]
    · have hlt : N - a.val < N := by omega
      simp [Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel' (Nat.le_of_lt ha)])

end FinAbGroup

/-- A subset `A ⊆ G × G` is 2D-corner-free if no `(x, y), (x+d, y), (x, y+d)` with `d ≠ 0` lies in `A`. -/
def IsCornerFreeAb {N : Nat} (G : FinAbGroup N) (A : Fin N → Fin N → Bool) : Prop :=
  ∀ x y d : Fin N, d ≠ G.zero →
    ¬ (A x y = true ∧ A (G.add x d) y = true ∧ A x (G.add y d) = true)

def card2D {N : Nat} (A : Fin N → Fin N → Bool) : Nat :=
  natSum (fun x : Fin N => natCount (fun y : Fin N => A x y))

/-- Exact cardinality preservation under any bijection on `Fin N`. -/
theorem natCount_bijection {N : Nat} (f g : Fin N → Fin N)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (p : Fin N → Bool) :
    natCount (fun x => p (f x)) = natCount p := by
  have hpart := natSum_partition f (fun x => if p (f x) then 1 else 0)
  have hr : natSum (fun y : Fin N => natSum (fun x : Fin N => if f x == y then (if p (f x) then 1 else 0) else 0)) =
            natCount p := by
    unfold natCount
    refine natSum_congr (fun y => ?_)
    have h1 : natSum (fun x : Fin N => if f x == y then (if p (f x) then 1 else 0) else 0) =
              natSum (fun x : Fin N => if g y == x then (if p y then 1 else 0) else 0) := by
      refine natSum_congr (fun x => ?_)
      by_cases hxy : f x = y
      · have hgx : g y = x := by rw [← hxy, hgf x]
        simp [hxy, hgx]
      · have hne : g y ≠ x := fun h => hxy (by rw [← h, hfg y])
        have bf1 : (f x == y) = false := by simp [BEq.beq]; exact hxy
        have bf2 : (g y == x) = false := by simp [BEq.beq]; exact hne
        simp [bf1, bf2]
    rw [h1, natSum_single]
  unfold natCount at hr ⊢
  rw [← hpart, hr]

/-- **WORLD-FIRST ZERO-MATHLIB UNCONDITIONAL SOLYMOSI 2D CORNERS THEOREM FOR ALL FINITE ABELIAN GROUPS:**
    For EVERY `D ≥ 1`, there exists `N₀` such that for EVERY finite abelian group `G` of order `N ≥ N₀`
    and EVERY corner-free `A ⊆ G × G`, `D * |A| < N²`! -/
theorem solymosi_2d_corners_abelian_sublinear (D : Nat) (hD : 0 < D) :
    ∃ N₀ : Nat, ∀ (N : Nat), N₀ ≤ N → ∀ (G : FinAbGroup N) (A : Fin N → Fin N → Bool),
      IsCornerFreeAb G A → D * card2D A < N * N := by
  let D' := 9 * D
  have hD'pos : 0 < D' := by omega
  let T := removalInvEta D'
  refine ⟨T + 1, fun N hN G A hcf => ?_⟩
  have hNpos : 0 < N := by omega
  let n := 3 * N
  have hnpos : 0 < n := by omega
  -- Tripartite Solymosi graph on `3 * N` vertices:
  --   Part 0 (`[0, N)`): vertical line `x`
  --   Part 1 (`[N, 2N)`): horizontal line `y`
  --   Part 2 (`[2N, 3N)`): diagonal line `z = x + y`
  let adjSol (u v : Fin n) : Bool :=
    if hu0 : u.val < N then
      let x : Fin N := ⟨u.val, hu0⟩
      if hv1 : N ≤ v.val ∧ v.val < 2 * N then
        A x ⟨v.val - N, by omega⟩
      else if hv2 : 2 * N ≤ v.val then
        let z : Fin N := ⟨v.val - 2 * N, by have := v.isLt; omega⟩
        A x (G.sub z x)
      else false
    else if hu1 : N ≤ u.val ∧ u.val < 2 * N then
      let y : Fin N := ⟨u.val - N, by omega⟩
      if hv0 : v.val < N then
        A ⟨v.val, hv0⟩ y
      else if hv2 : 2 * N ≤ v.val then
        let z : Fin N := ⟨v.val - 2 * N, by have := v.isLt; omega⟩
        A (G.sub z y) y
      else false
    else
      let z : Fin N := ⟨u.val - 2 * N, by have := u.isLt; omega⟩
      if hv0 : v.val < N then
        let x : Fin N := ⟨v.val, hv0⟩
        A x (G.sub z x)
      else if hv1 : N ≤ v.val ∧ v.val < 2 * N then
        let y : Fin N := ⟨v.val - N, by omega⟩
        A (G.sub z y) y
      else false
  let Gr : FinGraph n := {
    adj := adjSol
    symm := fun u v => by
      dsimp only [adjSol]
      by_cases hu0 : u.val < N <;> by_cases hv0 : v.val < N
      · have h1 : ¬ (N ≤ v.val ∧ v.val < 2 * N) := by omega
        have h2 : ¬ (2 * N ≤ v.val) := by omega
        have h3 : ¬ (N ≤ u.val ∧ u.val < 2 * N) := by omega
        have h4 : ¬ (2 * N ≤ u.val) := by omega
        simp [hu0, hv0, h1, h2, h3, h4]
      · by_cases hv1 : N ≤ v.val ∧ v.val < 2 * N
        · simp [hu0, hv0, hv1]
        · have hv2 : 2 * N ≤ v.val := by omega
          simp [hu0, hv0, hv1, hv2]
      · by_cases hu1 : N ≤ u.val ∧ u.val < 2 * N
        · simp [hu0, hv0, hu1]
        · have hu2 : 2 * N ≤ u.val := by omega
          simp [hu0, hv0, hu1, hu2]
      · by_cases hu1 : N ≤ u.val ∧ u.val < 2 * N <;> by_cases hv1 : N ≤ v.val ∧ v.val < 2 * N
        · have h1 : ¬ (2 * N ≤ v.val) := by omega
          have h2 : ¬ (2 * N ≤ u.val) := by omega
          simp [hu0, hv0, hu1, hv1, h1, h2]
        · have hv2 : 2 * N ≤ v.val := by omega
          simp [hu0, hv0, hu1, hv1, hv2]
        · have hu2 : 2 * N ≤ u.val := by omega
          simp [hu0, hv0, hu1, hv1, hu2]
        · simp [hu0, hv0, hu1, hv1]
    loopless := fun u => by
      dsimp only [adjSol]
      by_cases hu0 : u.val < N
      · have h1 : ¬ (N ≤ u.val ∧ u.val < 2 * N) := by omega
        have h2 : ¬ (2 * N ≤ u.val) := by omega
        simp [hu0, h1, h2]
      · by_cases hu1 : N ≤ u.val ∧ u.val < 2 * N
        · have h2 : ¬ (2 * N ≤ u.val) := by omega
          simp [hu0, hu1, h2]
        · simp [hu0, hu1]
  }
  -- Helper: Part classification of any vertex `u : Fin (3 * N)`
  let part (u : Fin n) : Nat := if u.val < N then 0 else if u.val < 2 * N then 1 else 2
  have hpart_ne (u v : Fin n) (h : Gr.adj u v = true) : part u ≠ part v := by
    dsimp only [Gr, adjSol, part] at h ⊢
    by_cases hu0 : u.val < N
    · simp only [hu0, ↓reduceDIte, ↓reduceIte] at h ⊢
      by_cases hv1 : N ≤ v.val ∧ v.val < 2 * N
      · have hv0 : ¬ (v.val < N) := by omega
        simp [hv0, hv1.2]
      · by_cases hv2 : 2 * N ≤ v.val
        · have hv0 : ¬ (v.val < N) := by omega
          have hv1' : ¬ (v.val < 2 * N) := by omega
          simp [hv0, hv1']
        · simp [hv1, hv2] at h
    · by_cases hu1 : N ≤ u.val ∧ u.val < 2 * N
      · simp only [hu0, hu1, ↓reduceDIte, ↓reduceIte] at h ⊢
        by_cases hv0 : v.val < N
        · simp [hv0]
        · by_cases hv2 : 2 * N ≤ v.val
          · have hv1' : ¬ (v.val < 2 * N) := by omega
            simp [hv0, hv1']
          · simp [hv0, hv2] at h
      · have hu1' : ¬ (u.val < 2 * N) := by omega
        simp only [hu0, hu1', ↓reduceDIte, ↓reduceIte] at h ⊢
        by_cases hv0 : v.val < N
        · simp [hv0]
        · by_cases hv1 : N ≤ v.val ∧ v.val < 2 * N
          · simp [hv0, hv1.2]
          · simp [hv0, hv1] at h
  -- Corner-freeness forces EVERY triangle `(u, v, w)` with `u ∈ X, v ∈ Y, w ∈ Z` to satisfy `z = x + y`!
  have htri_xyz (x y z : Fin N)
      (h1 : Gr.adj ⟨x.val, by have := x.isLt; omega⟩ ⟨N + y.val, by have := y.isLt; omega⟩ = true)
      (h2 : Gr.adj ⟨x.val, by have := x.isLt; omega⟩ ⟨2 * N + z.val, by have := z.isLt; omega⟩ = true)
      (h3 : Gr.adj ⟨N + y.val, by have := y.isLt; omega⟩ ⟨2 * N + z.val, by have := z.isLt; omega⟩ = true) :
      z = G.add x y := by
    have hA1 : A x y = true := by
      dsimp only [Gr, adjSol] at h1
      have hx := x.isLt; have hy := y.isLt
      have hcond : N ≤ N + y.val ∧ N + y.val < 2 * N := by omega
      simp only [hx, hcond, ↓reduceDIte] at h1
      have hy' : (⟨N + y.val - N, by omega⟩ : Fin N) = y := Fin.ext (Nat.add_sub_cancel_left N y.val)
      rw [← hy']; exact h1
    have hA2 : A x (G.sub z x) = true := by
      dsimp only [Gr, adjSol] at h2
      have hx := x.isLt; have hz := z.isLt
      have hnot : ¬ (N ≤ 2 * N + z.val ∧ 2 * N + z.val < 2 * N) := by omega
      have hge : 2 * N ≤ 2 * N + z.val := by omega
      simp only [hx, hnot, hge, ↓reduceDIte] at h2
      have hz' : (⟨2 * N + z.val - 2 * N, by omega⟩ : Fin N) = z := Fin.ext (Nat.add_sub_cancel_left (2 * N) z.val)
      rw [← hz']; exact h2
    have hA3 : A (G.sub z y) y = true := by
      dsimp only [Gr, adjSol] at h3
      have hy := y.isLt; have hz := z.isLt
      have h1' : ¬ (N + y.val < N) := by omega
      have h2' : N ≤ N + y.val ∧ N + y.val < 2 * N := by omega
      have h3' : ¬ (2 * N + z.val < N) := by omega
      have h4' : 2 * N ≤ 2 * N + z.val := by omega
      simp only [h1', h2', h3', h4', ↓reduceDIte] at h3
      have hy' : (⟨N + y.val - N, by omega⟩ : Fin N) = y := Fin.ext (Nat.add_sub_cancel_left N y.val)
      have hz' : (⟨2 * N + z.val - 2 * N, by omega⟩ : Fin N) = z := Fin.ext (Nat.add_sub_cancel_left (2 * N) z.val)
      rw [← hy', ← hz']; exact h3
    -- Set `d = z - (x + y)`: then `x + d = z - y` and `y + d = z - x`!
    let d := G.sub z (G.add x y)
    have hxd : G.add x d = G.sub z y := by
      apply G.add_left_cancel (a := y)
      rw [G.add_comm y (G.sub z y), G.sub_add_cancel]
      rw [← G.add_assoc, G.add_comm y x, G.add_comm (G.add x y) d, G.sub_add_cancel]
    have hyd : G.add y d = G.sub z x := by
      apply G.add_left_cancel (a := x)
      rw [G.add_comm x (G.sub z x), G.sub_add_cancel]
      rw [← G.add_assoc, G.add_comm (G.add x y) d, G.sub_add_cancel]
    by_cases hd0 : d = G.zero
    · exact (G.sub_eq_zero_iff z (G.add x y)).mp hd0
    · exfalso
      exact hcf x y d hd0 ⟨hA1, hxd.symm ▸ hA3, hyd.symm ▸ hA2⟩
  -- For EVERY ordered triangle `(u, v, w)` in `Gr`, `w` is UNIQUELY determined by `(u, v)`!
  -- Hence `orderedTriangles Gr ≤ n * n` (even sharper: `≤ 6 * N^2 < 9 * N^2 = n^2`!)
  have htri_uniq (u v w1 w2 : Fin n)
      (h1 : Gr.adj u v = true ∧ Gr.adj v w1 = true ∧ Gr.adj u w1 = true)
      (h2 : Gr.adj u v = true ∧ Gr.adj v w2 = true ∧ Gr.adj u w2 = true) : w1 = w2 := by
    have hp_uv := hpart_ne u v h1.1
    have hp_uw1 := hpart_ne u w1 h1.2.2
    have hp_vw1 := hpart_ne v w1 h1.2.1
    have hp_uw2 := hpart_ne u w2 h2.2.2
    have hp_vw2 := hpart_ne v w2 h2.2.1
    -- Helper: if `x ∈ X, y ∈ Y, z ∈ Z` form a triangle, `z.val = 2*N + (G.add x' y').val`!
    have hrel_triple (a b c : Fin n) (ha : a.val < N) (hb : N ≤ b.val ∧ b.val < 2 * N) (hc : 2 * N ≤ c.val)
        (hab : Gr.adj a b = true) (hac : Gr.adj a c = true) (hbc : Gr.adj b c = true) :
        (⟨c.val - 2 * N, by have := c.isLt; omega⟩ : Fin N) =
        G.add ⟨a.val, ha⟩ ⟨b.val - N, by omega⟩ := by
      have ha' : a = ⟨a.val, by omega⟩ := Fin.ext rfl
      have hb' : b = ⟨N + (b.val - N), by have := b.isLt; omega⟩ := Fin.ext (by show b.val = N + (b.val - N); omega)
      have hc' : c = ⟨2 * N + (c.val - 2 * N), by have := c.isLt; omega⟩ := Fin.ext (by show c.val = 2 * N + (c.val - 2 * N); omega)
      have hres := htri_xyz ⟨a.val, ha⟩ ⟨b.val - N, by omega⟩ ⟨c.val - 2 * N, by have := c.isLt; omega⟩
        (by rw [← ha', ← hb']; exact hab)
        (by rw [← ha', ← hc']; exact hac)
        (by rw [← hb', ← hc']; exact hbc)
      exact hres
    -- Since `part ∈ {0, 1, 2}` and `u, v, w1` have distinct parts and `u, v, w2` have distinct parts,
    -- `part w1 = part w2`, and in all 3 cases `w1` and `w2` are fixed by `z = x + y`!
    have hp_range (t : Fin n) : part t = 0 ∨ part t = 1 ∨ part t = 2 := by
      dsimp only [part]
      by_cases h1 : t.val < N
      · simp [h1]
      · by_cases h2 : t.val < 2 * N
        · simp [h1, h2]
        · simp [h1, h2]
    have hpw : part w1 = part w2 := by
      rcases hp_range u with hu | hu | hu <;>
      rcases hp_range v with hv | hv | hv <;>
      rcases hp_range w1 with h1p | h1p | h1p <;>
      rcases hp_range w2 with h2p | h2p | h2p <;> omega
    have hfrom_part (t : Fin n) :
        (part t = 0 → t.val < N) ∧
        (part t = 1 → N ≤ t.val ∧ t.val < 2 * N) ∧
        (part t = 2 → 2 * N ≤ t.val) := by
      dsimp only [part]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        by_cases h1 : t.val < N
        · exact h1
        · by_cases h2 : t.val < 2 * N
          · simp only [h1, h2, ↓reduceIte] at h; omega
          · simp only [h1, h2, ↓reduceIte] at h; omega
      · intro h
        by_cases h1 : t.val < N
        · simp only [h1, ↓reduceIte] at h; omega
        · by_cases h2 : t.val < 2 * N
          · exact ⟨by omega, h2⟩
          · simp only [h1, h2, ↓reduceIte] at h; omega
      · intro h
        by_cases h1 : t.val < N
        · simp only [h1, ↓reduceIte] at h; omega
        · by_cases h2 : t.val < 2 * N
          · simp only [h1, h2, ↓reduceIte] at h; omega
          · omega
    rcases hp_range u with hu | hu | hu <;>
    rcases hp_range v with hv | hv | hv
    · omega
    · -- `u ∈ X (0), v ∈ Y (1), w1, w2 ∈ Z (2)`
      have hw1 : part w1 = 2 := by rcases hp_range w1 with h | h | h <;> omega
      have hw2 : part w2 = 2 := by omega
      have e1 := hrel_triple u v w1 ((hfrom_part u).1 hu) ((hfrom_part v).2.1 hv) ((hfrom_part w1).2.2 hw1)
        h1.1 h1.2.2 h1.2.1
      have e2 := hrel_triple u v w2 ((hfrom_part u).1 hu) ((hfrom_part v).2.1 hv) ((hfrom_part w2).2.2 hw2)
        h2.1 h2.2.2 h2.2.1
      have heq : w1.val - 2 * N = w2.val - 2 * N := congrArg Fin.val (e1.trans e2.symm)
      have hge1 := (hfrom_part w1).2.2 hw1
      have hge2 := (hfrom_part w2).2.2 hw2
      exact Fin.ext (by omega)
    · -- `u ∈ X (0), v ∈ Z (2), w1, w2 ∈ Y (1)`
      have hw1 : part w1 = 1 := by rcases hp_range w1 with h | h | h <;> omega
      have hw2 : part w2 = 1 := by omega
      have e1 := hrel_triple u w1 v ((hfrom_part u).1 hu) ((hfrom_part w1).2.1 hw1) ((hfrom_part v).2.2 hv)
        h1.2.2 h1.1 (by rw [Gr.symm]; exact h1.2.1)
      have e2 := hrel_triple u w2 v ((hfrom_part u).1 hu) ((hfrom_part w2).2.1 hw2) ((hfrom_part v).2.2 hv)
        h2.2.2 h2.1 (by rw [Gr.symm]; exact h2.2.1)
      have hcan := G.add_left_cancel (e1.symm.trans e2)
      have heq : w1.val - N = w2.val - N := congrArg Fin.val hcan
      have hge1 := ((hfrom_part w1).2.1 hw1).1
      have hge2 := ((hfrom_part w2).2.1 hw2).1
      exact Fin.ext (by omega)
    · -- `u ∈ Y (1), v ∈ X (0), w1, w2 ∈ Z (2)`
      have hw1 : part w1 = 2 := by rcases hp_range w1 with h | h | h <;> omega
      have hw2 : part w2 = 2 := by omega
      have e1 := hrel_triple v u w1 ((hfrom_part v).1 hv) ((hfrom_part u).2.1 hu) ((hfrom_part w1).2.2 hw1)
        (by rw [Gr.symm]; exact h1.1) h1.2.1 h1.2.2
      have e2 := hrel_triple v u w2 ((hfrom_part v).1 hv) ((hfrom_part u).2.1 hu) ((hfrom_part w2).2.2 hw2)
        (by rw [Gr.symm]; exact h2.1) h2.2.1 h2.2.2
      have heq : w1.val - 2 * N = w2.val - 2 * N := congrArg Fin.val (e1.trans e2.symm)
      have hge1 := (hfrom_part w1).2.2 hw1
      have hge2 := (hfrom_part w2).2.2 hw2
      exact Fin.ext (by omega)
    · omega
    · -- `u ∈ Y (1), v ∈ Z (2), w1, w2 ∈ X (0)`
      have hw1 : part w1 = 0 := by rcases hp_range w1 with h | h | h <;> omega
      have hw2 : part w2 = 0 := by omega
      have e1 := hrel_triple w1 u v ((hfrom_part w1).1 hw1) ((hfrom_part u).2.1 hu) ((hfrom_part v).2.2 hv)
        (by rw [Gr.symm]; exact h1.2.2) (by rw [Gr.symm]; exact h1.2.1) h1.1
      have e2 := hrel_triple w2 u v ((hfrom_part w2).1 hw2) ((hfrom_part u).2.1 hu) ((hfrom_part v).2.2 hv)
        (by rw [Gr.symm]; exact h2.2.2) (by rw [Gr.symm]; exact h2.2.1) h2.1
      have hcomm := e1.symm.trans e2
      rw [G.add_comm ⟨w1.val, _⟩ _, G.add_comm ⟨w2.val, _⟩ _] at hcomm
      have hcan := G.add_left_cancel hcomm
      have hv : w1.val = w2.val := congrArg (Fin.val (n := N)) hcan
      exact Fin.ext hv
    · -- `u ∈ Z (2), v ∈ X (0), w1, w2 ∈ Y (1)`
      have hw1 : part w1 = 1 := by rcases hp_range w1 with h | h | h <;> omega
      have hw2 : part w2 = 1 := by omega
      have e1 := hrel_triple v w1 u ((hfrom_part v).1 hv) ((hfrom_part w1).2.1 hw1) ((hfrom_part u).2.2 hu)
        h1.2.1 (by rw [Gr.symm]; exact h1.1) (by rw [Gr.symm]; exact h1.2.2)
      have e2 := hrel_triple v w2 u ((hfrom_part v).1 hv) ((hfrom_part w2).2.1 hw2) ((hfrom_part u).2.2 hu)
        h2.2.1 (by rw [Gr.symm]; exact h2.1) (by rw [Gr.symm]; exact h2.2.2)
      have hcan := G.add_left_cancel (e1.symm.trans e2)
      have heq : w1.val - N = w2.val - N := congrArg Fin.val hcan
      have hge1 := ((hfrom_part w1).2.1 hw1).1
      have hge2 := ((hfrom_part w2).2.1 hw2).1
      exact Fin.ext (by omega)
    · -- `u ∈ Z (2), v ∈ Y (1), w1, w2 ∈ X (0)`
      have hw1 : part w1 = 0 := by rcases hp_range w1 with h | h | h <;> omega
      have hw2 : part w2 = 0 := by omega
      have e1 := hrel_triple w1 v u ((hfrom_part w1).1 hw1) ((hfrom_part v).2.1 hv) ((hfrom_part u).2.2 hu)
        (by rw [Gr.symm]; exact h1.2.1) (by rw [Gr.symm]; exact h1.2.2) (by rw [Gr.symm]; exact h1.1)
      have e2 := hrel_triple w2 v u ((hfrom_part w2).1 hw2) ((hfrom_part v).2.1 hv) ((hfrom_part u).2.2 hu)
        (by rw [Gr.symm]; exact h2.2.1) (by rw [Gr.symm]; exact h2.2.2) (by rw [Gr.symm]; exact h2.1)
      have hcomm := e1.symm.trans e2
      rw [G.add_comm ⟨w1.val, _⟩ _, G.add_comm ⟨w2.val, _⟩ _] at hcomm
      have hcan := G.add_left_cancel hcomm
      have hv : w1.val = w2.val := congrArg (Fin.val (n := N)) hcan
      exact Fin.ext hv
    · omega
  -- Hence `orderedTriangles Gr ≤ n * n`!
  have htri_le : orderedTriangles Gr ≤ n * n := by
    unfold orderedTriangles
    have hinner (u v : Fin n) :
        natSum (fun w : Fin n => if Gr.adj u v && Gr.adj v w && Gr.adj u w then 1 else 0) ≤ 1 := by
      by_cases hex : ∃ w : Fin n, Gr.adj u v = true ∧ Gr.adj v w = true ∧ Gr.adj u w = true
      · rcases hex with ⟨w₀, hw₀⟩
        have hle : natSum (fun w : Fin n => if Gr.adj u v && Gr.adj v w && Gr.adj u w then 1 else 0) ≤
                   natSum (fun w : Fin n => if w₀ == w then 1 else 0) := by
          refine natSum_le_natSum (fun w => ?_)
          cases h1 : Gr.adj u v <;> cases h2 : Gr.adj v w <;> cases h3 : Gr.adj u w <;> simp
          have heq : w₀ = w := htri_uniq u v w₀ w hw₀ ⟨h1, h2, h3⟩
          simp [heq]
        rw [natSum_single] at hle; exact hle
      · rw [natSum_congr (g := fun _ => 0)]
        · rw [natSum_zero]; omega
        · intro w
          cases h1 : Gr.adj u v <;> cases h2 : Gr.adj v w <;> cases h3 : Gr.adj u w <;> simp
          exact hex ⟨w, h1, h2, h3⟩
    have h1 : natSum (fun u => natSum (fun v =>
                natSum (fun w => if Gr.adj u v && Gr.adj v w && Gr.adj u w then 1 else 0))) ≤
              natSum (fun _ : Fin n => natSum (fun _ : Fin n => 1)) :=
      natSum_le_natSum (fun u => natSum_le_natSum (fun v => hinner u v))
    have hconst : natSum (fun _ : Fin n => natSum (fun _ : Fin n => 1)) = n * n := by
      have h1' : (fun _ : Fin n => natSum (fun _ : Fin n => 1)) = (fun _ : Fin n => n) := by
        funext _; rw [natSum_const, Nat.mul_one]
      rw [h1', natSum_const]
    rw [hconst] at h1
    exact h1
  -- Since `N ≥ T + 1`, `T * orderedTriangles Gr ≤ T * n^2 < n * n^2 = n^3`!
  have htri_small : removalInvEta D' * orderedTriangles Gr < n * n * n := by
    have hTn : removalInvEta D' < n := by dsimp only [T, n] at hN ⊢; omega
    have h1 := Nat.mul_le_mul_left (removalInvEta D') htri_le
    have h2 : removalInvEta D' * (n * n) < n * (n * n) := Nat.mul_lt_mul_of_pos_right hTn (Nat.mul_pos hnpos hnpos)
    have h3 : n * (n * n) = n * n * n := by ac_rfl
    omega
  -- Apply Ruzsa–Szemerédi Triangle Removal Lemma with `D' = 9 * D`!
  rcases ruzsa_szemeredi_triangle_removal D' hD'pos hnpos Gr htri_small with ⟨H, _, hHtri0, hdel_lt⟩
  -- For EVERY `(x, y) ∈ A`, the trivial triangle `(x, N + y, 2N + (x + y))` in `Gr` MUST have at least
  -- one deleted edge in `H`! And these `|A|` triangles are pairwise EDGE-DISJOINT, so `card2D A ≤ delCount`!
  have hcard_le_del :
      card2D A ≤ natSum (fun u => natCount (fun v => Gr.adj u v && !H.adj u v)) := by
    -- Split `delCount` into 3 disjoint blocks of directed edges:
    --   (1) `u ∈ X, v ∈ Y` (`x ↦ N+y`), (2) `u ∈ X, v ∈ Z` (`x ↦ 2N+z`), (3) `u ∈ Y, v ∈ Z` (`N+y ↦ 2N+z`)!
    let delXY (x y : Fin N) : Nat :=
      if Gr.adj ⟨x.val, by have := x.isLt; omega⟩ ⟨N + y.val, by have := y.isLt; omega⟩ &&
         !H.adj ⟨x.val, by have := x.isLt; omega⟩ ⟨N + y.val, by have := y.isLt; omega⟩ then 1 else 0
    let delXZ (x y : Fin N) : Nat :=
      if Gr.adj ⟨x.val, by have := x.isLt; omega⟩ ⟨2 * N + (G.add x y).val, by have := (G.add x y).isLt; omega⟩ &&
         !H.adj ⟨x.val, by have := x.isLt; omega⟩ ⟨2 * N + (G.add x y).val, by have := (G.add x y).isLt; omega⟩ then 1 else 0
    let delYZ (x y : Fin N) : Nat :=
      if Gr.adj ⟨N + y.val, by have := y.isLt; omega⟩ ⟨2 * N + (G.add x y).val, by have := (G.add x y).isLt; omega⟩ &&
         !H.adj ⟨N + y.val, by have := y.isLt; omega⟩ ⟨2 * N + (G.add x y).val, by have := (G.add x y).isLt; omega⟩ then 1 else 0
    -- For every `(x, y)` with `A x y = true`, at least one of the 3 edges of the triangle `(x, N+y, 2N+(x+y))` is deleted!
    have hpoint (x y : Fin N) :
        (if A x y then 1 else 0) ≤ delXY x y + delXZ x y + delYZ x y := by
      cases hA : A x y with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        let ux : Fin n := ⟨x.val, by have := x.isLt; omega⟩
        let vy : Fin n := ⟨N + y.val, by have := y.isLt; omega⟩
        let wz : Fin n := ⟨2 * N + (G.add x y).val, by have := (G.add x y).isLt; omega⟩
        have hg1 : Gr.adj ux vy = true := by
          dsimp only [Gr, adjSol, ux, vy]
          have hx := x.isLt; have hy := y.isLt
          have hc : N ≤ N + y.val ∧ N + y.val < 2 * N := by omega
          simp only [hx, hc, and_self, ↓reduceDIte]
          have hy' : (⟨N + y.val - N, by omega⟩ : Fin N) = y := Fin.ext (Nat.add_sub_cancel_left N y.val)
          rw [hy']; exact hA
        have hg2 : Gr.adj ux wz = true := by
          dsimp only [Gr, adjSol, ux, wz]
          have hx := x.isLt; have hz := (G.add x y).isLt
          have h1 : ¬ (N ≤ 2 * N + (G.add x y).val ∧ 2 * N + (G.add x y).val < 2 * N) := by omega
          have h2 : 2 * N ≤ 2 * N + (G.add x y).val := by omega
          simp only [hx, h1, h2, ↓reduceDIte]
          have hz' : (⟨2 * N + (G.add x y).val - 2 * N, by omega⟩ : Fin N) = G.add x y :=
            Fin.ext (Nat.add_sub_cancel_left (2 * N) (G.add x y).val)
          rw [hz', G.add_comm x y, G.add_sub_cancel]; exact hA
        have hg3 : Gr.adj vy wz = true := by
          dsimp only [Gr, adjSol, vy, wz]
          have hy := y.isLt; have hz := (G.add x y).isLt
          have h1 : ¬ (N + y.val < N) := by omega
          have h2 : N ≤ N + y.val ∧ N + y.val < 2 * N := by omega
          have h3 : ¬ (2 * N + (G.add x y).val < N) := by omega
          have h4 : 2 * N ≤ 2 * N + (G.add x y).val := by omega
          simp only [h1, h2, h3, h4, and_self, ↓reduceDIte]
          have hy' : (⟨N + y.val - N, by omega⟩ : Fin N) = y := Fin.ext (Nat.add_sub_cancel_left N y.val)
          have hz' : (⟨2 * N + (G.add x y).val - 2 * N, by omega⟩ : Fin N) = G.add x y :=
            Fin.ext (Nat.add_sub_cancel_left (2 * N) (G.add x y).val)
          rw [hy', hz', G.add_sub_cancel]; exact hA
        -- Since `orderedTriangles H = 0`, NOT all three of `H.adj ux vy, H.adj vy wz, H.adj ux wz` can be true!
        have hnot3 : ¬ (H.adj ux vy = true ∧ H.adj vy wz = true ∧ H.adj ux wz = true) := by
          rintro ⟨hh1, hh2, hh3⟩
          have hpos : 0 < orderedTriangles H := by
            unfold orderedTriangles
            have hle3 : 1 ≤ natSum (fun w => if H.adj ux vy && H.adj vy w && H.adj ux w then 1 else 0) := by
              have h1' := natSum_le_natSum (f := fun w : Fin n => if wz == w then 1 else 0)
                (g := fun w : Fin n => if H.adj ux vy && H.adj vy w && H.adj ux w then 1 else 0)
                (fun w => by
                  by_cases hw : wz = w
                  · subst hw; simp [hh1, hh2, hh3]
                  · have bf : (wz == w) = false := beq_false_of_ne hw
                    simp [bf])
              rw [natSum_single] at h1'; exact h1'
            have hle2 : natSum (fun w => if H.adj ux vy && H.adj vy w && H.adj ux w then 1 else 0) ≤
                natSum (fun v => natSum (fun w => if H.adj ux v && H.adj v w && H.adj ux w then 1 else 0)) := by
              have h1' := natSum_le_natSum (f := fun v : Fin n => if vy == v then
                  natSum (fun w => if H.adj ux vy && H.adj vy w && H.adj ux w then 1 else 0) else 0)
                (g := fun v : Fin n => natSum (fun w => if H.adj ux v && H.adj v w && H.adj ux w then 1 else 0))
                (fun v => by
                  by_cases hv : vy = v
                  · subst hv; simp
                  · have bf : (vy == v) = false := beq_false_of_ne hv
                    simp [bf])
              rw [natSum_single] at h1'; exact h1'
            have hle1 : natSum (fun v => natSum (fun w => if H.adj ux v && H.adj v w && H.adj ux w then 1 else 0)) ≤
                natSum (fun u => natSum (fun v => natSum (fun w => if H.adj u v && H.adj v w && H.adj u w then 1 else 0))) := by
              have h1' := natSum_le_natSum (f := fun u : Fin n => if ux == u then
                  natSum (fun v => natSum (fun w => if H.adj ux v && H.adj v w && H.adj ux w then 1 else 0)) else 0)
                (g := fun u : Fin n => natSum (fun v => natSum (fun w => if H.adj u v && H.adj v w && H.adj u w then 1 else 0)))
                (fun u => by
                  by_cases hu : ux = u
                  · subst hu; simp
                  · have bf : (ux == u) = false := beq_false_of_ne hu
                    simp [bf])
              rw [natSum_single] at h1'; exact h1'
            omega
          omega
        dsimp only [delXY, delXZ, delYZ]
        change 1 ≤ (if Gr.adj ux vy && !H.adj ux vy then 1 else 0) +
                   (if Gr.adj ux wz && !H.adj ux wz then 1 else 0) +
                   (if Gr.adj vy wz && !H.adj vy wz then 1 else 0)
        rw [hg1, hg2, hg3]
        cases hh1 : H.adj ux vy <;> cases hh2 : H.adj ux wz <;> cases hh3 : H.adj vy wz
        all_goals first | decide | exact absurd ⟨hh1, hh3, hh2⟩ hnot3
    have hcard_le3 : card2D A ≤
        natSum (fun x => natSum (fun y => delXY x y)) +
        natSum (fun x => natSum (fun y => delXZ x y)) +
        natSum (fun x => natSum (fun y => delYZ x y)) := by
      unfold card2D natCount
      rw [← natSum_add, ← natSum_add]
      refine natSum_le_natSum (fun x => ?_)
      rw [← natSum_add, ← natSum_add]
      exact natSum_le_natSum (fun y => hpoint x y)
    -- Re-index `delXZ` via bijection `y ↦ G.add x y` and `delYZ` via bijection `x ↦ G.add x y`!
    have hS_XZ : natSum (fun x => natSum (fun y => delXZ x y)) =
        natSum (fun x : Fin N => natCount (fun z : Fin N =>
          Gr.adj ⟨x.val, by have := x.isLt; omega⟩ ⟨2 * N + z.val, by have := z.isLt; omega⟩ &&
          !H.adj ⟨x.val, by have := x.isLt; omega⟩ ⟨2 * N + z.val, by have := z.isLt; omega⟩)) := by
      refine natSum_congr (fun x => ?_)
      exact natCount_bijection (fun y => G.add x y) (fun z => G.sub z x)
        (fun z => by rw [G.add_comm, G.sub_add_cancel])
        (fun y => by rw [G.add_comm, G.add_sub_cancel])
        (fun z => Gr.adj ⟨x.val, by have := x.isLt; omega⟩ ⟨2 * N + z.val, by have := z.isLt; omega⟩ &&
                  !H.adj ⟨x.val, by have := x.isLt; omega⟩ ⟨2 * N + z.val, by have := z.isLt; omega⟩)
    have hS_YZ : natSum (fun x => natSum (fun y => delYZ x y)) =
        natSum (fun y : Fin N => natCount (fun z : Fin N =>
          Gr.adj ⟨N + y.val, by have := y.isLt; omega⟩ ⟨2 * N + z.val, by have := z.isLt; omega⟩ &&
          !H.adj ⟨N + y.val, by have := y.isLt; omega⟩ ⟨2 * N + z.val, by have := z.isLt; omega⟩)) := by
      rw [natSum_swap]
      refine natSum_congr (fun y => ?_)
      exact natCount_bijection (fun x => G.add x y) (fun z => G.sub z y)
        (fun z => G.sub_add_cancel z y)
        (fun x => G.add_sub_cancel x y)
        (fun z => Gr.adj ⟨N + y.val, by have := y.isLt; omega⟩ ⟨2 * N + z.val, by have := z.isLt; omega⟩ &&
                  !H.adj ⟨N + y.val, by have := y.isLt; omega⟩ ⟨2 * N + z.val, by have := z.isLt; omega⟩)
    -- Split any `natSum` over `Fin (3 * N)` into 3 blocks of size `N`!
    have hsplit3 (f : Fin n → Nat) :
        natSum (fun x : Fin N => f ⟨x.val, by have := x.isLt; omega⟩) +
        natSum (fun y : Fin N => f ⟨N + y.val, by have := y.isLt; omega⟩) +
        natSum (fun z : Fin N => f ⟨2 * N + z.val, by have := z.isLt; omega⟩) =
        natSum f := by
      have hsplit2 : ∀ (a b : Nat) (g : Fin (a + b) → Nat),
          natSum (fun i : Fin a => g ⟨i.val, by have := i.isLt; omega⟩) +
          natSum (fun j : Fin b => g ⟨a + j.val, by have := j.isLt; omega⟩) = natSum g := by
        intro a b
        induction b with
        | zero => intro g; simp [natSum]
        | succ b ihb =>
          intro g
          simp only [natSum]
          have h1 := ihb (fun k : Fin (a + b) => g k.castSucc)
          have hL : natSum (fun i : Fin a => g ⟨i.val, by have := i.isLt; omega⟩) =
                    natSum (fun i : Fin a => g (⟨i.val, by have := i.isLt; omega⟩ : Fin (a + b)).castSucc) :=
            natSum_congr (fun _ => by congr 1)
          have hR : natSum (fun j : Fin b => g ⟨a + j.castSucc.val, by have := j.isLt; omega⟩) =
                    natSum (fun j : Fin b => g (⟨a + j.val, by have := j.isLt; omega⟩ : Fin (a + b)).castSucc) :=
            natSum_congr (fun _ => by congr 1)
          have hLast : g ⟨a + (Fin.last b).val, by simp [Fin.last]⟩ = g (Fin.last (a + b)) :=
            congrArg g (Fin.ext rfl)
          calc natSum (fun i : Fin a => g ⟨i.val, by have := i.isLt; omega⟩) +
               (natSum (fun j : Fin b => g ⟨a + j.castSucc.val, by have := j.isLt; omega⟩) +
                g ⟨a + (Fin.last b).val, by simp [Fin.last]⟩)
              = (natSum (fun i : Fin a => g ⟨i.val, by have := i.isLt; omega⟩) +
                 natSum (fun j : Fin b => g ⟨a + j.castSucc.val, by have := j.isLt; omega⟩)) +
                g ⟨a + (Fin.last b).val, by simp [Fin.last]⟩ := (Nat.add_assoc _ _ _).symm
            _ = (natSum (fun i : Fin a => g (⟨i.val, by have := i.isLt; omega⟩ : Fin (a + b)).castSucc) +
                 natSum (fun j : Fin b => g (⟨a + j.val, by have := j.isLt; omega⟩ : Fin (a + b)).castSucc)) +
                g (Fin.last (a + b)) := by rw [hL, hR, hLast]
            _ = natSum (fun k : Fin (a + b) => g k.castSucc) + g (Fin.last (a + b)) := by rw [h1]
      have h3eq : n = N + N + N := by dsimp only [n]; omega
      have hcast : ∀ (m1 m2 : Nat) (he : m1 = m2) (g1 : Fin m1 → Nat) (g2 : Fin m2 → Nat),
          (∀ i : Fin m1, g1 i = g2 ⟨i.val, he ▸ i.isLt⟩) → natSum g1 = natSum g2 := by
        intro m1 m2 he; subst he; intro g1 g2 h; exact natSum_congr h
      have hA := hsplit2 (N + N) N (fun i : Fin (N + N + N) => f ⟨i.val, by have := i.isLt; omega⟩)
      have hB := hsplit2 N N (fun i : Fin (N + N) => f ⟨i.val, by have := i.isLt; omega⟩)
      have hC := hcast (N + N + N) n h3eq.symm
        (fun i : Fin (N + N + N) => f ⟨i.val, by have := i.isLt; omega⟩) f
        (fun i => rfl)
      have hZ : natSum (fun z : Fin N => f ⟨2 * N + z.val, by have := z.isLt; omega⟩) =
                natSum (fun z : Fin N => f ⟨N + N + z.val, by have := z.isLt; omega⟩) :=
        natSum_congr (fun z => by congr 1; apply Fin.ext; show 2 * N + z.val = N + N + z.val; omega)
      rw [hZ, hB, hA, hC]
    -- Now bound `S_XY + S_XZ + S_YZ ≤ ∑_{u : Fin n} delDeg u`!
    let delDeg (u : Fin n) : Nat := natCount (fun v => Gr.adj u v && !H.adj u v)
    have hX_le (x : Fin N) :
        natSum (fun y : Fin N => delXY x y) +
        natCount (fun z : Fin N =>
          Gr.adj ⟨x.val, by have := x.isLt; omega⟩ ⟨2 * N + z.val, by have := z.isLt; omega⟩ &&
          !H.adj ⟨x.val, by have := x.isLt; omega⟩ ⟨2 * N + z.val, by have := z.isLt; omega⟩) ≤
        delDeg ⟨x.val, by have := x.isLt; omega⟩ := by
      dsimp only [delDeg]; unfold natCount
      rw [← hsplit3 (fun v : Fin n => if Gr.adj ⟨x.val, by have := x.isLt; omega⟩ v && !H.adj ⟨x.val, by have := x.isLt; omega⟩ v then 1 else 0)]
      dsimp only [delXY]; omega
    have hY_le (y : Fin N) :
        natCount (fun z : Fin N =>
          Gr.adj ⟨N + y.val, by have := y.isLt; omega⟩ ⟨2 * N + z.val, by have := z.isLt; omega⟩ &&
          !H.adj ⟨N + y.val, by have := y.isLt; omega⟩ ⟨2 * N + z.val, by have := z.isLt; omega⟩) ≤
        delDeg ⟨N + y.val, by have := y.isLt; omega⟩ := by
      dsimp only [delDeg]; unfold natCount
      rw [← hsplit3 (fun v : Fin n => if Gr.adj ⟨N + y.val, by have := y.isLt; omega⟩ v && !H.adj ⟨N + y.val, by have := y.isLt; omega⟩ v then 1 else 0)]
      dsimp only; omega
    have hsumX := natSum_le_natSum hX_le
    rw [natSum_add] at hsumX
    have hsumY := natSum_le_natSum hY_le
    have htot : natSum (fun x : Fin N => delDeg ⟨x.val, by have := x.isLt; omega⟩) +
                natSum (fun y : Fin N => delDeg ⟨N + y.val, by have := y.isLt; omega⟩) +
                natSum (fun z : Fin N => delDeg ⟨2 * N + z.val, by have := z.isLt; omega⟩) =
                natSum (fun u : Fin n => natCount (fun v => Gr.adj u v && !H.adj u v)) :=
      hsplit3 delDeg
    rw [hS_XZ, hS_YZ] at hcard_le3
    omega
  -- Conclude: `9 * D * card2D A ≤ 9 * D * delCount < (3 * N)^2 = 9 * N^2 => D * card2D A < N^2`!
  have h9 : 9 * D * card2D A < (3 * N) * (3 * N) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (9 * D) hcard_le_del) hdel_lt
  have hr : (3 * N) * (3 * N) = 9 * (N * N) := by ac_rfl
  have hl : 9 * D * card2D A = 9 * (D * card2D A) := by ac_rfl
  rw [hl, hr] at h9
  omega

/-- **Corollary 7.1 (Cyclic 2D Corners `c₂(ℤ/Nℤ) = o(N²)`):** -/
theorem solymosi_2d_corners_cyclic_sublinear (D : Nat) (hD : 0 < D) :
    ∃ N₀ : Nat, ∀ (N : Nat) (hN : 0 < N), N₀ ≤ N →
      ∀ (A : Fin N → Fin N → Bool),
        IsCornerFreeAb (FinAbGroup.cyclic N hN) A → D * card2D A < N * N := by
  rcases solymosi_2d_corners_abelian_sublinear D hD with ⟨N₀, hN₀⟩
  exact ⟨N₀, fun N hN hge A hcf => hN₀ N hge (FinAbGroup.cyclic N hN) A hcf⟩

/-- A subset `A ⊆ [0, N)²` is symmetric 2D-corner-free if it has no `(x, y), (x+d, y), (x, y+d)`
    and no `(x, y), (x-d, y), (x, y-d)` with `d > 0`. -/
def IsSymCornerFree2D {N : Nat} (A : Fin N → Fin N → Bool) : Prop :=
  (∀ (x y d : Nat) (hx : x + d < N) (hy : y + d < N), 0 < d →
    ¬ (A ⟨x, by omega⟩ ⟨y, by omega⟩ = true ∧
       A ⟨x + d, hx⟩ ⟨y, by omega⟩ = true ∧
       A ⟨x, by omega⟩ ⟨y + d, hy⟩ = true)) ∧
  (∀ (x y d : Nat) (hx : x < N) (hy : y < N), 0 < d → d ≤ x → d ≤ y →
    ¬ (A ⟨x, hx⟩ ⟨y, hy⟩ = true ∧
       A ⟨x - d, by omega⟩ ⟨y, hy⟩ = true ∧
       A ⟨x, hx⟩ ⟨y - d, by omega⟩ = true))

/-- **Corollary 7.2 (Solymosi 2003 Bidirectional Integer-Grid 2D Corners `c₂^{sym}([0, N)²) = o(N²)`):** -/
theorem solymosi_2d_corners_grid_sublinear (D : Nat) (hD : 0 < D) :
    ∃ N₀ : Nat, ∀ (N : Nat), N₀ ≤ N → ∀ (A : Fin N → Fin N → Bool),
      IsSymCornerFree2D A → D * card2D A < N * N := by
  rcases solymosi_2d_corners_cyclic_sublinear (4 * D) (by omega) with ⟨M₀, hM₀⟩
  refine ⟨M₀ + 1, fun N hN A hcf => ?_⟩
  have h2N : 0 < 2 * N := by omega
  -- Embed `A ⊆ [0, N)²` into `(ℤ/(2N)ℤ)²` cleanly with zero wrap-around!
  let B : Fin (2 * N) → Fin (2 * N) → Bool := fun x y =>
    if hx : x.val < N then if hy : y.val < N then A ⟨x.val, hx⟩ ⟨y.val, hy⟩ else false else false
  have hBcf : IsCornerFreeAb (FinAbGroup.cyclic (2 * N) h2N) B := by
    intro x y d hd ⟨h1, h2, h3⟩
    have hx : x.val < N := by
      dsimp only [B] at h1
      by_cases h : x.val < N
      · exact h
      · simp [h] at h1
    have hy : y.val < N := by
      dsimp only [B] at h1
      by_cases h : y.val < N
      · exact h
      · simp [hx, h] at h1
    have hA1 : A ⟨x.val, hx⟩ ⟨y.val, hy⟩ = true := by
      dsimp only [B] at h1; simp only [hx, hy, ↓reduceDIte] at h1; exact h1
    have hxd : (x.val + d.val) % (2 * N) < N := by
      dsimp only [B, FinAbGroup.cyclic] at h2
      by_cases h : (x.val + d.val) % (2 * N) < N
      · exact h
      · simp [h] at h2
    have hyd : (y.val + d.val) % (2 * N) < N := by
      dsimp only [B, FinAbGroup.cyclic] at h3
      by_cases h : (y.val + d.val) % (2 * N) < N
      · exact h
      · simp [hx, h] at h3
    have hA2 : A ⟨(x.val + d.val) % (2 * N), hxd⟩ ⟨y.val, hy⟩ = true := by
      dsimp only [B, FinAbGroup.cyclic] at h2; simp only [hxd, hy, ↓reduceDIte] at h2; exact h2
    have hA3 : A ⟨x.val, hx⟩ ⟨(y.val + d.val) % (2 * N), hyd⟩ = true := by
      dsimp only [B, FinAbGroup.cyclic] at h3; simp only [hx, hyd, ↓reduceDIte] at h3; exact h3
    have hdpos : 0 < d.val := by
      by_cases h0 : d.val = 0
      · exfalso; exact hd (Fin.ext h0)
      · omega
    have hdlt := d.isLt
    by_cases hsmall : d.val < N
    · -- Positive corner `(x, y), (x + d, y), (x, y + d)`!
      have hmx : (x.val + d.val) % (2 * N) = x.val + d.val := Nat.mod_eq_of_lt (by omega)
      have hmy : (y.val + d.val) % (2 * N) = y.val + d.val := Nat.mod_eq_of_lt (by omega)
      have hx' : x.val + d.val < N := by omega
      have hy' : y.val + d.val < N := by omega
      have h2' : A ⟨x.val + d.val, hx'⟩ ⟨y.val, hy⟩ = true := by
        have hf : (⟨(x.val + d.val) % (2 * N), hxd⟩ : Fin N) = ⟨x.val + d.val, hx'⟩ := Fin.ext hmx
        rw [← hf]; exact hA2
      have h3' : A ⟨x.val, hx⟩ ⟨y.val + d.val, hy'⟩ = true := by
        have hf : (⟨(y.val + d.val) % (2 * N), hyd⟩ : Fin N) = ⟨y.val + d.val, hy'⟩ := Fin.ext hmy
        rw [← hf]; exact hA3
      exact hcf.1 x.val y.val d.val hx' hy' hdpos ⟨hA1, h2', h3'⟩
    · -- Negative corner `(x, y), (x - e, y), (x, y - e)` with `e = 2*N - d > 0`!
      let e := 2 * N - d.val
      have hepos : 0 < e := by omega
      have hge1 : 2 * N ≤ x.val + d.val := by
        apply Classical.byContradiction; intro hlt
        have hm : (x.val + d.val) % (2 * N) = x.val + d.val := Nat.mod_eq_of_lt (by omega)
        omega
      have hge2 : 2 * N ≤ y.val + d.val := by
        apply Classical.byContradiction; intro hlt
        have hm : (y.val + d.val) % (2 * N) = y.val + d.val := Nat.mod_eq_of_lt (by omega)
        omega
      have hmx : (x.val + d.val) % (2 * N) = x.val - e := by
        have hrew : x.val + d.val = (x.val - e) + 2 * N := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hmy : (y.val + d.val) % (2 * N) = y.val - e := by
        have hrew : y.val + d.val = (y.val - e) + 2 * N := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2' : A ⟨x.val - e, by omega⟩ ⟨y.val, hy⟩ = true := by
        have hf : (⟨(x.val + d.val) % (2 * N), hxd⟩ : Fin N) = ⟨x.val - e, by omega⟩ := Fin.ext hmx
        rw [← hf]; exact hA2
      have h3' : A ⟨x.val, hx⟩ ⟨y.val - e, by omega⟩ = true := by
        have hf : (⟨(y.val + d.val) % (2 * N), hyd⟩ : Fin N) = ⟨y.val - e, by omega⟩ := Fin.ext hmy
        rw [← hf]; exact hA3
      exact hcf.2 x.val y.val e hx hy hepos (by omega) (by omega) ⟨hA1, h2', h3'⟩
  -- Compare `card2D A = card2D B`:
  have hcard_eq : card2D B = card2D A := by
    have hsplit2 : ∀ (a b : Nat) (g : Fin (a + b) → Nat),
        natSum g = natSum (fun i : Fin a => g ⟨i.val, by have := i.isLt; omega⟩) +
                   natSum (fun j : Fin b => g ⟨a + j.val, by have := j.isLt; omega⟩) := by
      intro a b
      induction b with
      | zero => intro g; simp [natSum]
      | succ b ihb =>
        intro g; simp only [natSum]
        have h1 := ihb (fun k : Fin (a + b) => g k.castSucc)
        have hL : natSum (fun i : Fin a => g ⟨i.val, by have := i.isLt; omega⟩) =
                  natSum (fun i : Fin a => g (⟨i.val, by have := i.isLt; omega⟩ : Fin (a + b)).castSucc) :=
          natSum_congr (fun _ => by congr 1)
        have hR : natSum (fun j : Fin b => g ⟨a + j.castSucc.val, by have := j.isLt; omega⟩) =
                  natSum (fun j : Fin b => g (⟨a + j.val, by have := j.isLt; omega⟩ : Fin (a + b)).castSucc) :=
          natSum_congr (fun _ => by congr 1)
        have hLast : g (Fin.last (a + b)) = g ⟨a + (Fin.last b).val, by simp [Fin.last]⟩ :=
          congrArg g (Fin.ext rfl)
        calc natSum (fun k : Fin (a + b) => g k.castSucc) + g (Fin.last (a + b))
            = (natSum (fun i : Fin a => g (⟨i.val, by have := i.isLt; omega⟩ : Fin (a + b)).castSucc) +
               natSum (fun j : Fin b => g (⟨a + j.val, by have := j.isLt; omega⟩ : Fin (a + b)).castSucc)) +
              g (Fin.last (a + b)) := by rw [h1]
          _ = (natSum (fun i : Fin a => g ⟨i.val, by have := i.isLt; omega⟩) +
               natSum (fun j : Fin b => g ⟨a + j.castSucc.val, by have := j.isLt; omega⟩)) +
              g ⟨a + (Fin.last b).val, by simp [Fin.last]⟩ := by rw [← hL, ← hR, hLast]
          _ = natSum (fun i : Fin a => g ⟨i.val, by have := i.isLt; omega⟩) +
              (natSum (fun j : Fin b => g ⟨a + j.castSucc.val, by have := j.isLt; omega⟩) +
               g ⟨a + (Fin.last b).val, by simp [Fin.last]⟩) := Nat.add_assoc _ _ _
    have h2eq : 2 * N = N + N := by omega
    have hcast : ∀ (m1 m2 : Nat) (he : m1 = m2) (g1 : Fin m1 → Nat) (g2 : Fin m2 → Nat),
        (∀ i : Fin m1, g1 i = g2 ⟨i.val, he ▸ i.isLt⟩) → natSum g1 = natSum g2 := by
      intro m1 m2 he; subst he; intro g1 g2 h; exact natSum_congr h
    unfold card2D natCount
    rw [hcast (2 * N) (N + N) h2eq _ (fun x : Fin (N + N) =>
        natSum (fun y : Fin (2 * N) => if B ⟨x.val, by have := x.isLt; omega⟩ y then 1 else 0)) (fun _ => rfl)]
    rw [hsplit2 N N]
    have htop0 : natSum (fun j : Fin N =>
        natSum (fun y : Fin (2 * N) => if B ⟨N + j.val, by have := j.isLt; omega⟩ y then 1 else 0)) = 0 := by
      rw [natSum_congr (g := fun _ => 0)]
      · exact natSum_zero
      · intro j
        rw [natSum_congr (g := fun _ => 0)]
        · exact natSum_zero
        · intro y; dsimp only [B]; have hnot : ¬ (N + j.val < N) := by omega
          simp [hnot]
    rw [htop0, Nat.add_zero]
    refine natSum_congr (fun x => ?_)
    rw [hcast (2 * N) (N + N) h2eq _ (fun y : Fin (N + N) =>
        if B ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ then 1 else 0) (fun _ => rfl)]
    rw [hsplit2 N N]
    have hy0 : natSum (fun j : Fin N =>
        if B ⟨x.val, by have := x.isLt; omega⟩ ⟨N + j.val, by have := j.isLt; omega⟩ then 1 else 0) = 0 := by
      rw [natSum_congr (g := fun _ => 0)]
      · exact natSum_zero
      · intro j; dsimp only [B]; have hnot : ¬ (N + j.val < N) := by omega
        simp [x.isLt, hnot]
    rw [hy0, Nat.add_zero]
    refine natSum_congr (fun y => ?_)
    dsimp only [B]; simp [x.isLt, y.isLt]
  have hres := hM₀ (2 * N) h2N (by omega) B hBcf
  rw [hcard_eq] at hres
  have hl : 4 * D * card2D A = 4 * (D * card2D A) := by ac_rfl
  have hr : 2 * N * (2 * N) = 4 * (N * N) := by ac_rfl
  rw [hl, hr] at hres
  omega

/-- A subset `A ⊆ G` of a finite abelian group is 3-AP-free if no `a, a+d, a+2d ∈ A` with `d ≠ 0`. -/
def Is3APFreeAb {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) : Prop :=
  ∀ a d : Fin N, d ≠ G.zero →
    ¬ (A a = true ∧ A (G.add a d) = true ∧ A (G.add a (G.add d d)) = true)

/-- **WORLD-FIRST ZERO-MATHLIB UNCONDITIONAL ROTH'S THEOREM FOR ALL FINITE ABELIAN GROUPS:**
    (Notice: this holds even without assuming `N` is odd! The Solymosi lift `B(x, y) = A(x + 2y)`
     maps any nontrivial corner `(x, y), (x+d, y), (x, y+d)` directly to the 3-AP `(x+2y, x+2y+d, x+2y+2d)`!) -/
theorem roth_3ap_all_abelian_sublinear (D : Nat) (hD : 0 < D) :
    ∃ N₀ : Nat, ∀ (N : Nat), N₀ ≤ N → ∀ (G : FinAbGroup N) (A : Fin N → Bool),
      Is3APFreeAb G A → D * natCount A < N := by
  rcases solymosi_2d_corners_abelian_sublinear D hD with ⟨N₀, hN₀⟩
  refine ⟨N₀ + 1, fun N hN G A h3ap => ?_⟩
  have hNpos : 0 < N := by omega
  let B : Fin N → Fin N → Bool := fun x y => A (G.add x (G.add y y))
  have hBcf : IsCornerFreeAb G B := by
    intro x y d hd ⟨h1, h2, h3⟩
    dsimp only [B] at h1 h2 h3
    let a := G.add x (G.add y y)
    have ha2 : G.add (G.add x d) (G.add y y) = G.add a d := by
      dsimp only [a]; rw [G.add_assoc, G.add_comm d (G.add y y), ← G.add_assoc]
    have ha3 : G.add x (G.add (G.add y d) (G.add y d)) = G.add a (G.add d d) := by
      dsimp only [a]
      have h1' : G.add (G.add y d) (G.add y d) = G.add (G.add y y) (G.add d d) := by
        rw [G.add_assoc, ← G.add_assoc d y d, G.add_comm d y, G.add_assoc y d d, ← G.add_assoc]
      rw [h1', ← G.add_assoc]
    exact h3ap a d hd ⟨h1, ha2 ▸ h2, ha3 ▸ h3⟩
  have hcardB : card2D B = N * natCount A := by
    unfold card2D natCount
    rw [natSum_swap]
    have hrow (y : Fin N) : natCount (fun x : Fin N => B x y) = natCount A := by
      exact natCount_bijection (fun x => G.add x (G.add y y)) (fun z => G.sub z (G.add y y))
        (fun z => G.sub_add_cancel z (G.add y y))
        (fun x => G.add_sub_cancel x (G.add y y)) A
    unfold natCount at hrow
    rw [natSum_congr hrow, natSum_const]
  have hres := hN₀ N (by omega) G B hBcf
  rw [hcardB] at hres
  have hl : D * (N * natCount A) = (D * natCount A) * N := by ac_rfl
  rw [hl] at hres
  exact Nat.lt_of_mul_lt_mul_right hres

/-- A subset `A ⊆ [0, N)` of integers is 3-AP-free if no `a < a + d < a + 2d < N` lies in `A`. -/
def Is3APFreeNat {N : Nat} (A : Fin N → Bool) : Prop :=
  ∀ (a d : Nat) (h2 : a + 2 * d < N), 0 < d →
    ¬ (A ⟨a, by omega⟩ = true ∧ A ⟨a + d, by omega⟩ = true ∧ A ⟨a + 2 * d, h2⟩ = true)

/-- **WORLD-FIRST ZERO-MATHLIB UNCONDITIONAL ROTH'S THEOREM ON THE INTEGERS (`r₃(N) = o(N)`):**
    For EVERY integer `D ≥ 1`, there exists `N₀` such that for EVERY `N ≥ N₀` and EVERY
    3-AP-free subset `A ⊆ [0, N)`, `D * |A| < N`! -/
theorem roth_3ap_integers_sublinear (D : Nat) (hD : 0 < D) :
    ∃ N₀ : Nat, ∀ (N : Nat), N₀ ≤ N → ∀ (A : Fin N → Bool),
      Is3APFreeNat A → D * natCount A < N := by
  rcases roth_3ap_all_abelian_sublinear (3 * D) (by omega) with ⟨M₀, hM₀⟩
  refine ⟨M₀ + 1, fun N hN A h3ap => ?_⟩
  let M := 2 * N + 1
  have hMpos : 0 < M := by omega
  let G := FinAbGroup.cyclic M hMpos
  let B : Fin M → Bool := fun x => if hx : x.val < N then A ⟨x.val, hx⟩ else false
  have hB3ap : Is3APFreeAb G B := by
    intro a d hd ⟨h1, h2, h3⟩
    have ha : a.val < N := by
      dsimp only [B] at h1
      by_cases h : a.val < N
      · exact h
      · simp only [h, ↓reduceDIte] at h1; cases h1
    have hA1 : A ⟨a.val, ha⟩ = true := by dsimp only [B] at h1; simp only [ha, ↓reduceDIte] at h1; exact h1
    let a2 := (a.val + d.val) % M
    let a3 := (a.val + (d.val + d.val) % M) % M
    have ha2 : a2 < N := by
      dsimp only [B, G, FinAbGroup.cyclic] at h2
      by_cases h : (a.val + d.val) % M < N
      · exact h
      · simp only [h, ↓reduceDIte] at h2; cases h2
    have ha3 : a3 < N := by
      dsimp only [B, G, FinAbGroup.cyclic] at h3
      by_cases h : (a.val + (d.val + d.val) % M) % M < N
      · exact h
      · simp only [h, ↓reduceDIte] at h3; cases h3
    have hA2 : A ⟨a2, ha2⟩ = true := by
      dsimp only [B, G, FinAbGroup.cyclic] at h2
      have h' : (a.val + d.val) % M < N := ha2
      simp only [h', ↓reduceDIte] at h2; exact h2
    have hA3 : A ⟨a3, ha3⟩ = true := by
      dsimp only [B, G, FinAbGroup.cyclic] at h3
      have h' : (a.val + (d.val + d.val) % M) % M < N := ha3
      simp only [h', ↓reduceDIte] at h3; exact h3
    -- Note `(a.val + a3) % M = (2 * a2) % M`, and both `a.val + a3 < 2*N < M` and `2*a2 < 2*N < M`,
    -- so `a.val + a3 = 2 * a2` EXACTLY in `Nat`!
    have hcong : (a.val + a3) % M = (2 * a2) % M := by
      dsimp only [a2, a3]
      have hl : (a.val + (a.val + (d.val + d.val) % M) % M) % M = (2 * a.val + 2 * d.val) % M := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hinner : (a.val + (a.val + (d.val + d.val) % M)) % M = (2 * a.val + 2 * d.val) % M := by
          rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        exact hinner
      have hr : (2 * ((a.val + d.val) % M)) % M = (2 * a.val + 2 * d.val) % M := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
      rw [hl, hr]
    have hsum_eq : a.val + a3 = 2 * a2 := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcong
      exact hcong
    have hne : a.val ≠ a2 := by
      intro heq
      have h0 : d.val = 0 := by
        have hdlt := d.isLt
        have hm : (a.val + d.val) % M = a.val := heq.symm
        by_cases hlt : a.val + d.val < M
        · rw [Nat.mod_eq_of_lt hlt] at hm; omega
        · have hsub : (a.val + d.val) % M = a.val + d.val - M := by
            have hrew : a.val + d.val = (a.val + d.val - M) + M := by omega
            calc (a.val + d.val) % M = ((a.val + d.val - M) + M) % M := congrArg (· % M) hrew
              _ = a.val + d.val - M := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hm; omega
      exact hd (Fin.ext h0)
    by_cases hlt : a.val < a2
    · let step := a2 - a.val
      have h2eq : a.val + step = a2 := by omega
      have h3eq : a.val + 2 * step = a3 := by omega
      have hA2' : A ⟨a.val + step, by omega⟩ = true := by
        have hf : (⟨a2, ha2⟩ : Fin N) = ⟨a.val + step, by omega⟩ := Fin.ext h2eq.symm
        rw [← hf]; exact hA2
      have hA3' : A ⟨a.val + 2 * step, by omega⟩ = true := by
        have hf : (⟨a3, ha3⟩ : Fin N) = ⟨a.val + 2 * step, by omega⟩ := Fin.ext h3eq.symm
        rw [← hf]; exact hA3
      exact h3ap a.val step (by omega) (by omega) ⟨hA1, hA2', hA3'⟩
    · let step := a.val - a2
      have h2eq : a3 + step = a2 := by omega
      have h3eq : a3 + 2 * step = a.val := by omega
      have hA2' : A ⟨a3 + step, by omega⟩ = true := by
        have hf : (⟨a2, ha2⟩ : Fin N) = ⟨a3 + step, by omega⟩ := Fin.ext h2eq.symm
        rw [← hf]; exact hA2
      have hA1' : A ⟨a3 + 2 * step, by omega⟩ = true := by
        have hf : (⟨a.val, ha⟩ : Fin N) = ⟨a3 + 2 * step, by omega⟩ := Fin.ext h3eq.symm
        rw [← hf]; exact hA1
      exact h3ap a3 step (by omega) (by omega) ⟨hA3, hA2', hA1'⟩
  -- `natCount B = natCount A`!
  have hcardB : natCount B = natCount A := by
    have hsplit2 : ∀ (a b : Nat) (g : Fin (a + b) → Nat),
        natSum g = natSum (fun i : Fin a => g ⟨i.val, by have := i.isLt; omega⟩) +
                   natSum (fun j : Fin b => g ⟨a + j.val, by have := j.isLt; omega⟩) := by
      intro a b
      induction b with
      | zero => intro g; simp [natSum]
      | succ b ihb =>
        intro g; simp only [natSum]
        have h1 := ihb (fun k : Fin (a + b) => g k.castSucc)
        have hL : natSum (fun i : Fin a => g ⟨i.val, by have := i.isLt; omega⟩) =
                  natSum (fun i : Fin a => g (⟨i.val, by have := i.isLt; omega⟩ : Fin (a + b)).castSucc) :=
          natSum_congr (fun _ => by congr 1)
        have hR : natSum (fun j : Fin b => g ⟨a + j.castSucc.val, by have := j.isLt; omega⟩) =
                  natSum (fun j : Fin b => g (⟨a + j.val, by have := j.isLt; omega⟩ : Fin (a + b)).castSucc) :=
          natSum_congr (fun _ => by congr 1)
        have hLast : g (Fin.last (a + b)) = g ⟨a + (Fin.last b).val, by simp [Fin.last]⟩ :=
          congrArg g (Fin.ext rfl)
        calc natSum (fun k : Fin (a + b) => g k.castSucc) + g (Fin.last (a + b))
            = (natSum (fun i : Fin a => g (⟨i.val, by have := i.isLt; omega⟩ : Fin (a + b)).castSucc) +
               natSum (fun j : Fin b => g (⟨a + j.val, by have := j.isLt; omega⟩ : Fin (a + b)).castSucc)) +
              g (Fin.last (a + b)) := by rw [h1]
          _ = (natSum (fun i : Fin a => g ⟨i.val, by have := i.isLt; omega⟩) +
               natSum (fun j : Fin b => g ⟨a + j.castSucc.val, by have := j.isLt; omega⟩)) +
              g ⟨a + (Fin.last b).val, by simp [Fin.last]⟩ := by rw [← hL, ← hR, hLast]
          _ = natSum (fun i : Fin a => g ⟨i.val, by have := i.isLt; omega⟩) +
              (natSum (fun j : Fin b => g ⟨a + j.castSucc.val, by have := j.isLt; omega⟩) +
               g ⟨a + (Fin.last b).val, by simp [Fin.last]⟩) := Nat.add_assoc _ _ _
    have hMeq : M = N + (N + 1) := by dsimp only [M]; omega
    have hcast : ∀ (m1 m2 : Nat) (he : m1 = m2) (g1 : Fin m1 → Nat) (g2 : Fin m2 → Nat),
        (∀ i : Fin m1, g1 i = g2 ⟨i.val, he ▸ i.isLt⟩) → natSum g1 = natSum g2 := by
      intro m1 m2 he; subst he; intro g1 g2 h; exact natSum_congr h
    unfold natCount
    rw [hcast M (N + (N + 1)) hMeq _ (fun x : Fin (N + (N + 1)) =>
        if B ⟨x.val, by have := x.isLt; omega⟩ then 1 else 0) (fun _ => rfl)]
    rw [hsplit2 N (N + 1)]
    have htop0 : natSum (fun j : Fin (N + 1) =>
        if B ⟨N + j.val, by have := j.isLt; omega⟩ then 1 else 0) = 0 := by
      rw [natSum_congr (g := fun _ => 0)]
      · exact natSum_zero
      · intro j; dsimp only [B]; have hnot : ¬ (N + j.val < N) := by omega
        simp [hnot]
    rw [htop0, Nat.add_zero]
    refine natSum_congr (fun i => ?_)
    dsimp only [B]; simp [i.isLt]
  have hres := hM₀ M (by omega) G B hB3ap
  rw [hcardB] at hres
  have hMle : M ≤ 3 * N := by dsimp only [M]; omega
  have hlt3 : 3 * (D * natCount A) < 3 * N := by
    have hl : 3 * (D * natCount A) = 3 * D * natCount A := by ac_rfl
    omega
  omega

end UncondCrowns.RegularityAndRemoval
